"""Exercise real Lake target resolution on a local, dependency-free package graph."""
from pathlib import Path
import os,subprocess,shutil,json,tempfile

def test_cache_entry():
    source=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="lake-index-") as folder:
        root=Path(folder)/"Qatlib"
        math=Path(folder)/"mathlib"
        client=Path(folder)/"Client"
        def package(d,deps,content):
            d.mkdir()
            (d/"lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            items=[]
            defs=""
            for dep,indirect in deps:
                if not indirect:
                    defs+=f'\n[[require]]\nname = "{dep.name}"\npath = "../{dep.name}"\n'
                items.append(dict(type="path",name=dep.name,scope="",dir="../"+dep.name,
                                  configFile="lakefile.toml",manifestFile="lake-manifest.json",inherited=indirect))
            (d/"lakefile.toml").write_text(f'name = "{d.name}"\n'+content+defs)
            (d/"lake-manifest.json").write_text(json.dumps(dict(version="1.3.0",name=d.name,lakeDir=".lake",
                          packagesDir=".lake/packages",fixedToolchain=False,packages=items)))
        package(math,[],'''
    [[lean_exe]]
    name = "cache"
    root = "MathCache"
    ''')
        (math/"MathCache.lean").write_text('''def main (args : List String) : IO UInt32 := do
      IO.println ("MATH_CACHE " ++ String.intercalate " " args)
      return if (← IO.getEnv "MATH_FAIL") == some "yes" then 7 else 0
    ''')
        package(root,[(math,False)],'''
    defaultTargets = ["Qatlib"]
    [[lean_lib]]
    name = "Qatlib"
    [[lean_exe]]
    name = "cache"
    root = "QatlibCache"
    srcDir = "scripts"
    [[lean_exe]]
    name = "get_cache"
    srcDir = "scripts"
    ''')
        (root/"Qatlib.lean").write_text("module\n")
        (root/"lake-cache.toml").write_text("")
        (root/"scripts").mkdir()
        shutil.copyfile(source/"QatlibCache.lean",root/"scripts/QatlibCache.lean")
        (root/"scripts/get_cache.lean").write_text('''def main (args : List String) : IO UInt32 := do
      IO.println ("LIB_CACHE " ++ String.intercalate " " args)
      return 0
    ''')
        package(client,[(root,False),(math,True)],"")
        def check(d,args,extra=False,rc=0,**env):
            proc=subprocess.run(["lake","exe",*args],env={**os.environ, "LAKE_ARTIFACT_CACHE":"true", **env},cwd=d,timeout=420,encoding="utf-8",
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            print(d.name,args,proc.returncode,proc.stdout[-800:],flush=True)
            assert proc.returncode==rc
            assert proc.stdout.count("MATH_CACHE ")==1
            expected = args[1:]
            if d == root and args == ["cache", "get"] and env.get("LAKE_ARTIFACT_CACHE") != "false":
                expected = ["get", "Mathlib"]
            assert "MATH_CACHE "+" ".join(expected) in proc.stdout.splitlines()
            assert proc.stdout.count("LIB_CACHE --after-mathlib")==int(extra)
        check(root,["cache","get"],True)
        subprocess.run(["lake","build"],cwd=root,check=True)
        check(root,["cache","get","Mathlib.Data.Real.Basic"])
        check(root,["cache","pack"])
        check(root,["mathlib/cache","get"])
        check(root,["cache","get"],MATH_FAIL="yes",rc=7)
        check(root,["cache","get"],LAKE_ARTIFACT_CACHE="false")
        check(client,["cache","get"])
        print("CACHE_ENTRY_OK")


if __name__ == "__main__":
    test_cache_entry()
