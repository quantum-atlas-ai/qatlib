#!/usr/bin/env python3
"""Run one Docs command and report bounded progress independently of its stdout."""
import argparse
from collections import deque
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import threading
import time

INTERVAL = 50
STALL = 600
TARGET = re.compile(r'\[(\d+)/(\d+)\]\s+(?:Built|Building|Ran|Replayed|Running)\s+([@+A-Za-z0-9_.:/-]+)')


def resources(root_pid):
    """Sum the command and its descendants without scanning the shared runner."""
    ticks = rss = io = 0
    pending = [root_pid]
    seen = set()
    while pending:
        pid = pending.pop()
        if pid in seen:
            continue
        seen.add(pid)
        root = Path('/proc') / str(pid)
        try:
            stat = (root / 'stat').read_text().rsplit(')', 1)[1].split()
            ticks += sum(map(int, stat[11:15]))
            rss += int(stat[21]) * os.sysconf('SC_PAGE_SIZE')
            for line in (root / 'io').read_text().splitlines():
                if line.startswith(('read_bytes:', 'write_bytes:')):
                    io += int(line.split()[1])
            for children in (root / 'task').glob('*/children'):
                pending.extend(map(int, children.read_text().split()))
        except (OSError, IndexError, ValueError):
            continue
    return ticks, rss, io


def output_size():
    base = Path('docbuild/.lake/build')
    size = 0
    for filename in ('api-docs.db', 'api-docs.db-wal', 'doc/index.html'):
        try:
            size += (base / filename).stat().st_size
        except FileNotFoundError:
            pass
    return size


def pressure(resource="memory"):
    try:
        return (Path('/proc/pressure') / resource).read_text().splitlines()[0].split()[1]
    except (OSError, IndexError):
        return 'unavailable'


def monitor(label, command, directory, *, interval=INTERVAL, stall=STALL, lock_fd=None):
    directory.mkdir(parents=True, exist_ok=True)
    started = last_progress = time.monotonic()
    ticks_per_second = os.sysconf('SC_CLK_TCK')
    last_ticks = 0
    last_target = ''
    failure_tail = deque(maxlen=30)
    schema_outdated = False
    secrets = [v for k, v in os.environ.items() if v and len(v) >= 6
               and re.search(r'TOKEN|SECRET|PASSWORD|CREDENTIAL|_KEY$', k, re.I)]
    events = deque(maxlen=128)

    def emit(event, **fields):
        row = dict(stage=label, event=event, elapsed_s=round(time.monotonic()-started, 2), **fields)
        events.append(row)
        print('docs-stage ' + json.dumps(row), flush=True)
        # Keep only safe telemetry. Command arguments and raw child output are not archived.
        path = directory / (label + '.jsonl')
        temp = path.with_suffix('.tmp')
        temp.write_text(''.join(json.dumps(r)+'\n' for r in events))
        temp.replace(path)

    def consume(pipe):
        nonlocal last_target, schema_outdated
        with pipe:
            for chunk in iter(lambda: pipe.readline(8192), b''):
                line = chunk.decode('utf-8', errors='replace').strip()
                match = TARGET.search(line)
                if match:
                    last_target = ' '.join(match.groups())[:200]
                if 'Database schema is outdated' in line:
                    schema_outdated = True
                for value in secrets:
                    line = line.replace(value, '***')
                line = re.sub(r'https?://[^\s@/]+@', 'https://***@', line)
                line = re.sub(r'(https?://[^\s?]+)\?\S+', r'\1?[redacted]', line)
                failure_tail.append(line[:700])

    emit('start', disk_free_mib=shutil.disk_usage('.').free//2**20, memory_pressure=pressure(), io_pressure=pressure('io'), output_bytes=output_size())
    child = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             start_new_session=True, pass_fds=(() if lock_fd is None else (lock_fd,)))
    thread = threading.Thread(target=consume, args=(child.stdout,), daemon=True)
    thread.start()

    stopping = None

    def forward(sig, frame):
        nonlocal stopping
        stopping = sig
        try:
            os.killpg(child.pid, sig)
            # The command owns a separate process group. Reap it before the outer timeout.
            signal.alarm(10)
        except ProcessLookupError:
            pass

    def kill_remaining(sig, frame):
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    old_alarm = signal.signal(signal.SIGALRM, kill_remaining)
    handlers = {sig: signal.signal(sig, forward) for sig in (signal.SIGTERM, signal.SIGINT)}
    try:
        previous_time = started
        warned = False
        prior = ('', output_size(), 0)
        while True:
            try:
                rc = child.wait(timeout=interval)
                break
            except subprocess.TimeoutExpired:
                now = time.monotonic()
                ticks, rss, io = resources(child.pid)
                size = output_size()
                snapshot = (last_target, size, io)
                if snapshot != prior:
                    last_progress = now
                    warned = False
                cpu = max(0, ticks-last_ticks)/ticks_per_second/(now-previous_time)
                last_ticks, previous_time, prior = ticks, now, snapshot
                quiet = now-last_progress
                activity = ('waiting-lock' if lock_fd is not None else
                            'computing' if cpu >= 0.01 else 'waiting')
                fields = dict(activity=activity, cpu_cores=round(cpu, 3), rss_mib=rss//2**20,
                              io_bytes=io, disk_free_mib=shutil.disk_usage('.').free//2**20,
                              memory_pressure=pressure(), io_pressure=pressure('io'), output_bytes=size, last_target=last_target,
                              since_progress_s=round(quiet, 1))
                emit('heartbeat', **fields)
                if quiet >= stall and not warned:
                    emit('no-observed-progress', **fields)
                    print(f'::warning::Docs stage {label} has no new target, output size, or I/O for {int(quiet)}s', flush=True)
                    warned = True
        thread.join()
        emit('finish', exit_code=rc, last_target=last_target, schema_outdated=schema_outdated,
             interrupted_by=signal.Signals(stopping).name if stopping is not None else None)
        summary = os.environ.get('GITHUB_STEP_SUMMARY')
        if summary:
            with open(summary, 'a') as stream:
                print(f'- {label} took {time.monotonic()-started:.1f}s (exit {rc}).', file=stream)
        if rc:
            for line in failure_tail:
                print('child | '+line, file=sys.stderr)
        return rc if rc >= 0 else 128-rc
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old_alarm)
        for sig, handler in handlers.items():
            signal.signal(sig, handler)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lock-fd', type=int)
    parser.add_argument('label')
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if not re.fullmatch('[a-zA-Z][a-zA-Z0-9-]*', args.label):
        parser.error('invalid phase')
    if not args.command:
        parser.error('missing command')
    sys.exit(monitor(args.label, args.command, Path(os.environ['RUNNER_TEMP'])/'docs-stages', lock_fd=args.lock_fd))
