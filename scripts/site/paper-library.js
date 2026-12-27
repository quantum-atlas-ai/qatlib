// Shared navigation for immutable, independently owned Metadata v4 snapshots.
window.paperLibrary = async function (root, ui) {
  const {node, link, route, t, dimensions, gradeBadge, gradeOptions, matchesGrade,
    fetchPinned=url=>fetch(url,{signal:AbortSignal.timeout(20000)})} = ui;
  const zh = document.documentElement.lang.startsWith('zh');
  const core = 'Qatlib';
  const response = await fetchPinned(root.dataset.paperSources);
  if (!response.ok) throw Error('Paper navigation HTTP ' + response.status);
  const registry = await response.json();
  if (registry[core].code !== root.dataset.publicCommit ||
      registry[core].revision !== root.dataset.coreMetadata) throw Error('Paper navigation version mismatch');
  const query = new URLSearchParams(location.search);
  const requested = ['paper','unit'].includes(root.dataset.liveReader) ? null : query.get('repo');
  if (requested && !Object.hasOwn(registry, requested)) throw Error(t('Unknown library', '未知论文仓'));
  const library = requested || core;
  const repos = Object.keys(registry);
  const label = key => registry[key][zh ? 'zh' : 'en'];
  const github = key => 'https://github.com/quantum-atlas-ai/' + (key === core ? 'qatlib' : key);
  const metadata = key => key === core ? 'https://github.com/' + root.dataset.metadataRepository : github(key);
  const raw = key => key === core ? root.dataset.metadataBase :
    'https://raw.githubusercontent.com/quantum-atlas-ai/' + key + '/' + registry[key].revision + '/metadata/';
  const transfers=registry[core].transfers||{};
  const origins=new Map(Object.entries(transfers).map(([id,row])=>[row.repository+'/'+row.paper,id]));
  function detail(key,id,hash='') {
    if (key===core && Object.hasOwn(transfers,id)) {
      const dest=transfers[id];
      if (Object.hasOwn(dest.providers||{},hash)) [key,id,hash]=dest.providers[hash];
      else {
        key=dest.repository;
        id=dest.paper;
        if (Object.hasOwn(dest.anchors||{},hash)) hash=dest.anchors[hash];
      }
    }
    return route((key===core ? 'papers/'+encodeURIComponent(id)+'/' :
      'paper.html?'+new URLSearchParams({repo:key,id}))+(hash ? '#'+encodeURIComponent(hash) : ''));
  }
  // Cross-repository citations are resolved through the same released snapshots as cards.
  function reference(target) {
    const named=/^external:quantum-atlas-ai\/(qatlib|Qatlib[A-Za-z]*)\/([A-Za-z0-9_]+)(?:[:#](.+))?$/.exec(target);
    if (named) {
      const key=named[1]==='qatlib'?core:named[1];
      if (Object.hasOwn(registry,key)) return detail(key,named[2],named[3]);
    }
    const [id,anchor]=target.split(/[:#]/,2);
    return Object.hasOwn(transfers,id) ? detail(core,id,anchor) : null;
  }
  function provenance(key,id) {
    const original=origins.get(key+'/'+id);
    if (!original) return null;
    const dest=transfers[original];
    const path='/blob/'+registry[key].revision+'/workflow/qatlib-transfer/v2026.12.10/papers/'+encodeURIComponent(original)+'.json';
    return {original, url:github(key)+path, archived:dest.archived||[], providers:dest.providers||{},
      retained:dest.retained||[], externalCoverage:registry[key].external_coverage?.[original]};
  }
  const number = n => n.toLocaleString('en-US');
  const statuses = {
    confirmed:t('Confirmed','已确认'), documented:t('Documented','仅记录'), no_defect:t('No defect','核查无误')
  };
  function findingCount(code, count) {
    const value = statuses[code]+' '+number(count);
    return zh && code === 'confirmed' ? value+' 论文勘误' : value;
  }
  const setLanguageLinks = () => {
    for (const a of document.querySelectorAll('.lang-options a')) {
      const dest = new URL(a.href);
      dest.search = location.search;
      dest.hash = location.hash;
      a.href = dest;
    }
  };
  setLanguageLinks();
  window.addEventListener('hashchange', setLanguageLinks);
  document.querySelector('.lang-options')?.addEventListener('click', setLanguageLinks, true);

  const version = key => registry[key].tag || (key===core ? registry[key].version : '');
  function tagLink(key) {
    const tag=version(key);
    return tag ? link(tag,github(key)+'/tree/'+encodeURIComponent(tag),'qt-tag') :
      link(registry[key].revision.slice(0,8),github(key)+'/commit/'+registry[key].revision,'qt-tag');
  }
  function snapshot(key) {
    const pin=node('div',null,'qt-snapshot');
    const spec=registry[key];
    pin.append(link(key,github(key)),tagLink(key),
      link('Metadata · '+spec.revision.slice(0,8),metadata(key)+'/tree/'+spec.revision+'/metadata'),
      link('Lean · '+spec.code.slice(0,8),github(key)+'/tree/'+spec.code));
    if (key!==core) pin.append(link('Qatlib '+spec.version,github(core)+'/tree/'+spec.qatlib));
    return pin;
  }
  function buildPanel() {
    const area = node('section', null, 'pl-build');
    const row = registry[core];
    const chain = node('div', null, 'pl-chain');
    const domains = repos.filter(key => key !== core).map(key => registry[key]);
    const same = domains.length && domains.every(d => d.qatlib === domains[0].qatlib && d.version === domains[0].version);
    const dependency = same
      ? link('Qatlib ' + domains[0].version, github(core) + '/blob/' + domains[0].qatlib + '/lakefile.toml')
      : node('strong', t('Qatlib at the pinned version', '各仓锁定的 Qatlib 版本'));
    chain.append(node('strong', 'Mathlib · Physlib'), node('span','→'),
      dependency, node('span','→'),
      node('strong', t('One domain library', '单个领域仓')));
    area.append(chain, node('p', t(
      'Each domain requires Qatlib directly. References to other papers add no Lake packages. Reading metadata runs no Lean builds.',
      '各领域仓直接依赖 Qatlib，彼此之间没有 Lake 依赖。引用论文不会引入新包，浏览本站不会编译 Lean。')));
    const note = node('p', t(
      'Choose a paper to plan its exact module build. The table links to recorded CI runs. Cache figures show fetched / requested Qatlib modules. The two independent jobs can run in parallel. Lean time includes dependency setup, compilation and the axiom audit.',
      '打开论文可查看单个模块的构建命令。缓存列给出实际取回 / 请求的 Qatlib 模块数。Metadata 和 Lean 可并行，Lean 作业时间包括取件、编译和公理审计。'), 'mr-muted');
    area.append(note);
    const table = node('table'), head = table.createTHead().insertRow(), body = table.createTBody();
    for (const text of [t('Domain','领域仓'), t('Lean / Qatlib','Lean / Qatlib'), 'Metadata',
      t('Cache','缓存'), t('Qatlib compiled','重编主库模块'), t('Verification','验证作业')]) head.append(node('th', text));
    for (const key of repos.filter(k => k !== core)) {
      const r = registry[key], tr = body.insertRow();
      const col = (...children) => {
        const td = tr.insertCell();
        td.dataset.heading = head.cells[td.cellIndex].textContent;
        td.append(...children);
      };
      col(link(label(key), 'papers.html?repo=' + key), node('small', key),tagLink(key));
      col(link(r.lean.split(':').pop() + ' / ' + r.version,
          github(key) + '/blob/' + r.revision + '/lake-manifest.json'),
        link('Qatlib · ' + r.qatlib.slice(0,8), github(core) + '/commit/' + r.qatlib, 'pl-pin'));
      col(link(r.revision.slice(0,8), metadata(key) + '/tree/' + r.revision + '/metadata'),
        link(t('Reference ', '配对 ') + r.reference.slice(0,8),
          metadata(core) + '/commit/' + r.reference, 'pl-pin'));
      if (r.qatlib !== row.code || r.reference !== row.revision || r.lean !== row.lean) {
        tr.cells[1].append(node('small', t('Core release on this site ', '本站主库 ') + row.version, 'mr-muted'));
      }
      const run = r.run;
      const workflow = (file, caption) => link(caption, github(key) + '/actions/workflows/' + file);
      const job = (id, caption) => link(caption + ' ↗', github(key) + '/actions/runs/' + id);
      const elapsed = sec => sec < 60 ? sec + 's' : Math.floor(sec/60) + 'm ' + sec%60 + 's';
      col(run ? run.fetched + ' / ' + run.requested : '—');
      col(run ? String(run.compiled) : '—');
      const data = run?.metadataJob ? job(run.metadataJob, 'Metadata ' + elapsed(run.metadataSeconds)) :
        workflow('verify.yml', 'Metadata ↗');
      const lean = run ? job(run.job, 'Lean ' + elapsed(run.duration)) : workflow('lean.yml', 'Lean ↗');
      col(data, document.createElement('br'), lean);
      if (run?.declarations) {
        tr.cells[5].append(node('small', t('Axioms checked for ', '公理审计覆盖 ') + number(run.declarations) +
          t(' declarations', ' 个声明')));
      }
    }
    area.append(table, link(t('Targeted builds and caches →','查看按模块构建和缓存指南 →'),route('getting-started.html')));
    return area;
  }

  async function catalog() {
    const tab = ['build','errata'].includes(query.get('tab')) ? query.get('tab') : '';
    const findings = tab === 'errata';
    const groupLabels={
      zoo:t('Quantum Algorithm Zoo · verified sources','Quantum Algorithm Zoo 已核对原文'),
      domain:t('Domain research','领域研究'),
      review:t('Sources under review','来源待核')
    };
    const grouping=registry[core].groups && {...registry[core].groups};
    if (grouping && origins.size) {
      grouping.domain=Object.keys(transfers);
      groupLabels.domain=t('Transferred to domain libraries','已移交领域仓');
    }
    const groups=grouping ? Object.keys(groupLabels).filter(k=>Array.isArray(grouping[k])) : [];
    const activeGroup=requested===core && groups.includes(query.get('group')) ? query.get('group') : '';
    const moved=activeGroup==='domain' && origins.size>0;
    const groupMembers=new Set(activeGroup ? grouping[activeGroup] : []);
    const total = repos.reduce((n,k) => n + registry[k].count, 0);
    const hero = node('header', null, 'pl-hero');
    const name = node('div');
    name.append(node('span', 'QATLIB  /  ' + registry[core].version, 'pl-kicker'),
      node('h1', t('Paper library','论文库')));
    hero.append(name);
    const summary = node('div', null, 'pl-summary');
    for (const [n, title] of [[total, t('Records','论文记录')], [repos.length-1, t('Domain libraries','领域仓')],
      [repos.filter(k=>k!==core && registry[k].count).length,t('With papers','已收录论文的领域仓')]]) {
      const stat = node('div');
      stat.append(node('strong',number(n)), node('span',title));
      summary.append(stat);
    }
    hero.append(summary);
    const tabs = node('nav', null, 'pl-tabs');
    tabs.setAttribute('aria-label', t('Paper views','论文视图'));
    for (const [key,title] of [['', t('Papers','全部论文')],['errata',t('Findings','论文勘误')],['build',t('Dependencies & builds','依赖与编译')]]) {
      const params = new URLSearchParams();
      if (key) params.set('tab',key);
      if (key !== 'build' && requested) params.set('repo',requested);
      if (key !== 'build' && activeGroup) params.set('group',activeGroup);
      const a = link(title,'papers.html' + (params.size ? '?' + params : ''));
      a.dataset.paperTab=key;
      if ((tab || '') === key) a.setAttribute('aria-current','page');
      tabs.append(a);
    }
    tabs.append(link(t('Module tree →','模块树 →'),route('units.html'),'qt-jump'));
    root.classList.add('pl-library');
    root.replaceChildren(hero,tabs);
    if (tab === 'build') {
      root.append(buildPanel());
      return;
    }

    const layout = node('div',null,'pl-layout');
    const sidebar = node('nav',null,'pl-sidebar');
    sidebar.setAttribute('aria-label', t('Libraries','选择论文仓'));
    const results = node('section',null,'pl-results');
    const filters = node('div',null,'mr-filter');
    const status = node('p',null,'pl-status');
    status.setAttribute('role','status');
    const errorBox = node('div',null,'pl-alert');
    const list = node('div',null,'pl-list');
    const pager = node('div',null,'pl-pager');
    function field(key,title,options) {
      const holder = node('label',title);
      const control = node(options ? 'select' : 'input');
      control.dataset.readerFilter = key;
      if (options) {
        for (const [value,text] of options) control.add(new Option(text,value));
        if (options.some(([v])=>v===query.get(key))) control.value=query.get(key);
      } else {
        control.type = 'search';
        control.id = 'explorer-search';
        control.placeholder = t('Title, author, DOI, arXiv, ID or module','标题、作者、DOI、arXiv、ID 或模块名');
        control.value = query.get('q') || new URLSearchParams(location.hash.slice(1)).get('q') || '';
      }
      holder.append(control);
      filters.append(holder);
      return control;
    }
    const search = field('search',t('Search papers','搜索论文'));
    const dim = field('dimension',t('Coverage','覆盖维度'),[['',t('Any dimension','任一维度')], ...dimensions]);
    const grade = field('grade',t('Grade','覆盖等级'),gradeOptions());
    const assessment = findings && field('status',t('Assessment','核查结论'),[['',t('All assessments','全部结论')], ...Object.entries(statuses)]);
    if (findings) {
      filters.classList.add('pl-four');
      results.append(node('p', t('Each finding belongs to one fixed source edition. Only confirmed assessments count as confirmed findings.',
        '勘误对应论文的固定版次。“仅记录”和“核查无误”均不计入已确认。'), 'pl-notice'));
    }
    const menu=node('details',null,'qt-drawer');
    menu.open=!matchMedia('(max-width:800px)').matches;
    menu.append(node('summary',requested ? label(requested) : t('All libraries','全部来源')));
    sidebar.append(menu);
    const sections=new Map();
    for (const key of ['', ...repos]) {
      const params = new URLSearchParams(location.search);
      params.delete('page');
      if (key) params.set('repo',key); else params.delete('repo');
      params.delete('group');
      const a = link('', 'papers.html?' + params, 'pl-option');
      a.dataset.library = key;
      if (key === (requested || '')) a.setAttribute('aria-current','true');
      const count = r => findings ? (r.findings ? Object.keys(r.findings).length : '—') : r.count;
      const n = key ? count(registry[key]) : repos.reduce((sum,k)=>sum+(Number(count(registry[k]))||0),0);
      a.append(node('span',key ? label(key) : t('All libraries','全部来源')),node('span',n === '—' ? n : number(n)));
      const row=node('div',null,'qt-repo');
      const children=node('div',null,'qt-children');
      if (key && n && n!=='—' && (!requested || key===requested || moved)) {
        const toggle=node('button',null,'qt-toggle');
        toggle.type='button';
        toggle.setAttribute('aria-label',t('Browse ','浏览 ')+label(key));
        toggle.setAttribute('aria-controls','tree-'+key);
        children.id='tree-'+key;
        const branch={children,limit:12,matches:[]};
        sections.set(key,branch);
        const expand=open=>{
          toggle.setAttribute('aria-expanded',String(open));
          children.hidden=!open;
          if (open) drawPapers(key,branch);
        };
        toggle.onclick=()=>expand(children.hidden);
        row.append(toggle);
        expand(key===requested);
      } else row.classList.add('qt-plain');
      row.append(a);
      menu.append(row,children);
    }
    function drawPapers(key,branch) {
      const {children,matches,limit}=branch;
      const fragment=document.createDocumentFragment();
      if (key===core && groups.length) {
        const categories=node('div',null,'qt-groups');
        for (const code of groups) {
          const params=new URLSearchParams(location.search);
          params.delete('page');
          params.set('repo',core);
          params.set('group',code);
          const a=link('',route('papers.html?'+params));
          a.dataset.sourceGroup=code;
          a.append(node('span',groupLabels[code]),node('small',number(grouping[code].length)));
          if (code===activeGroup) a.setAttribute('aria-current','page');
          categories.append(a);
        }
        fragment.append(categories);
      }
      for (const {id,p} of matches.slice(0,limit)) {
        const paper=node('details',null,'qt-paper'), head=node('summary');
        paper.dataset.paperNode=id;
        head.title=p.title;
        head.append(node('code',id),node('small',p.year));
        const links=node('div',null,'qt-children');
        links.append(link(p.title,detail(key,id),'qt-paper-title'),
          link(t('Claims','原文声明')+' · '+p.claims,detail(key,id,'claims')),
          link(t('Theorems','定理')+' · '+p.theorems,detail(key,id,'theorems')));
        const errors=registry[key].findings?.[id];
        for (const [eid,assessment] of Object.entries(errors||{})) {
          links.append(link(eid+' · '+statuses[assessment],detail(key,id,eid),'pl-'+assessment));
        }
        paper.append(head,links);
        fragment.append(paper);
      }
      if (matches.length>limit) {
        const more=node('button',t('Show more','展开更多')+' · '+limit+' / '+matches.length,'qt-more');
        more.onclick=()=>{
          branch.limit+=24;
          drawPapers(key,branch);
          children.querySelectorAll('summary')[limit].focus();
        };
        fragment.append(more);
      }
      children.replaceChildren(fragment);
    }
    layout.append(sidebar,results);
    root.append(layout);
    if (requested && !moved) results.append(snapshot(requested));
    if (requested===core && groups.length) {
      const controls=node('nav',null,'qt-scope');
      controls.setAttribute('aria-label',t('Core paper scope','主库论文范围'));
      for (const code of ['', ...groups]) {
        const params=new URLSearchParams(location.search);
        params.delete('page');
        if (code) params.set('group',code); else params.delete('group');
        const a=link(groupLabels[code]||t('All core papers','全部主库论文'),route('papers.html?'+params));
        a.dataset.sourceGroup=code;
        if (code===activeGroup) a.setAttribute('aria-current','page');
        controls.append(a);
      }
      const note=origins.size ? t(
        'Transferred records are read at their domain tags. Core totals exclude these records.',
        '移交的论文按领域仓发行标签读取。主库统计已扣除移交记录。') : t(
        'These groups describe the sources. All entries here belong to the Qatlib core release.',
        '分组仅说明文献范围。此处各组的结果均收录在当前主库版本中。');
      results.append(controls,node('p',note,'mr-muted qt-scope-note'));
    }
    results.append(filters,errorBox,status,list,pager);
    const selected = moved ? [...new Set(Object.values(transfers).map(t=>t.repository))] : requested ? [requested] : repos;
    const pending = selected.filter(k=>registry[k].count && (!findings || registry[k].findings));
    for (const key of selected) {
      if (findings && !registry[key].findings) {
        errorBox.append(node('p', label(key)+t(' · Findings index pending. Check individual papers.',' · 勘误索引待更新，可在单篇记录中查看。')));
      }
    }
    const entries = [];
    let remaining = pending.length;
    let page = Math.max(1,Number.parseInt(query.get('page'),10) || 1);
    const limit = 20;
    function card({key,id,p,grades,issues}) {
      const a = link('',detail(key,id,findings?'errata':''),'pl-row');
      a.dataset.readerItem = id;
      const top = node('div',null,'pl-meta');
      top.append(node('span', label(key),'pl-domain'), node('span',p.year),node('code',id));
      if (version(key)) top.append(node('span',version(key),'qt-tag'));
      const authors = p.authors || [];
      a.append(top, node('h3',p.title),node('p', authors.slice(0,4).join(', ') + (authors.length>4?' et al.':''),'pl-authors'));
      const bottom = node('div',null,'pl-bottom');
      const badges = node('div',null,'pl-grades');
      for (const [i,[k,title]] of dimensions.entries()) {
        const pair = node('span');
        pair.dataset.dimension = k;
        pair.title = title;
        pair.append(node('span', (zh?['数学','渐近','电路','资源']:['Math','Asympt.','Circuit','Resources'])[i]),gradeBadge(grades[k]));
        badges.append(pair);
      }
      bottom.append(badges,node('span', p.theorems+t(' theorems',' 条定理')));
      for (const code of Object.keys(statuses)) {
        const n = issues.filter(s=>s===code).length;
        if (n) bottom.append(node('span', findingCount(code,n),'pl-finding pl-'+code));
      }
      a.append(bottom);
      return a;
    }
    function sync() {
      const params = new URLSearchParams();
      if (requested) params.set('repo',requested);
      if (findings) params.set('tab','errata');
      for (const [key,val] of [['q',search.value],['dimension',dim.value],['grade',grade.value],
        ['status',assessment?.value],['page',page>1?page:'']]) if (val) params.set(key,val);
      if (activeGroup) params.set('group',activeGroup);
      history.replaceState(null,'',location.pathname+(params.size?'?'+params:''));
      setLanguageLinks();
      params.delete('page');
      for (const a of tabs.querySelectorAll('[data-paper-tab]')) {
        if (a.dataset.paperTab==='build') continue;
        const next=new URLSearchParams(params);
        if (a.dataset.paperTab==='errata') next.set('tab','errata');
        else { next.delete('tab');next.delete('status'); }
        a.href='papers.html'+(next.size?'?'+next:'');
      }
      params.delete('group');
      for (const a of sidebar.querySelectorAll('[data-library]')) {
        if (a.dataset.library) params.set('repo',a.dataset.library); else params.delete('repo');
        a.href = 'papers.html?' + params;
      }
      params.set('repo',core);
      for (const a of layout.querySelectorAll('[data-source-group]')) {
        if (a.dataset.sourceGroup) params.set('group',a.dataset.sourceGroup); else params.delete('group');
        a.href='papers.html?'+params;
      }
    }
    function render() {
      const q = search.value.trim().toLowerCase();
      const matches = entries.filter(r=>(!activeGroup || (moved ? origins.has(r.key+'/'+r.id) : groupMembers.has(r.id))) && r.text.includes(q) && matchesGrade(r.grades, dim.value, grade.value)
        && (!findings || (r.issues.length && (!assessment.value || r.issues.includes(assessment.value)))));
      for (const [key,branch] of sections) {
        const scoped=matches.filter(r=>r.key===key);
        if (scoped.length!==branch.matches.length || scoped.some((r,i)=>r!==branch.matches[i])) {
          branch.matches=scoped;
          branch.limit=12;
          if (!branch.children.hidden) drawPapers(key,branch);
        }
      }
      const pages = Math.ceil(matches.length/limit) || 1;
      if (!remaining) page = Math.min(pages,page);
      let note = number(matches.length) + t(' records',' 条记录');
      if (findings) {
        const values = matches.flatMap(r=>r.issues);
        note += '   ·   ' + Object.keys(statuses).map(k=>findingCount(k,values.filter(s=>s===k).length)).join('   /   ');
      } else note += t('   ·   Counted separately per library','   ·   同篇跨仓分别计数');
      if (remaining) note += t('   ·   Loading…','   ·   正在读取…');
      status.textContent = note;
      list.replaceChildren(...matches.slice((page-1)*limit,page*limit).map(card));
      const excluded = q && !findings && !activeGroup && (!requested || requested===core)
        && registry[core].excluded?.find(id=>id.toLowerCase()===q);
      if (excluded) {
        const notice = node('p',t('The core catalogue excludes this ID because the source edition is unavailable. ',
          '主库因原文不可得，已从目录中排除此条目。'));
        notice.append(link(excluded+t(' · View details and Lean source',' · 查看说明和 Lean 源码'),detail(core,excluded)));
        list.prepend(notice);
      } else if (!matches.length && !remaining) {
        list.append(node('p', requested && !registry[requested].count ? t('This library has no paper records yet.','此仓尚无论文记录。') :
          t('No matching records in the loaded indexes.','已加载的索引中没有匹配的记录。'),'mr-empty'));
      }
      pager.replaceChildren();
      if (pages > 1) {
        const move = (text,offset) => {
          const b = node('button',text);
          b.disabled = page+offset<1 || page+offset>pages || !!remaining;
          b.onclick = ()=>{page+=offset;sync();render();filters.scrollIntoView({block:'start'});};
          return b;
        };
        pager.append(move(t('Previous','上一页'),-1),node('span',page+' / '+pages),move(t('Next','下一页'),1));
      }
    }
    const change = ()=>{page=1;sync();render();};
    search.addEventListener('input',change);
    filters.addEventListener('change',change);
    async function load(key) {
      const spec = registry[key];
      const read = async path => {
        const r = await fetchPinned(new URL(path,raw(key)));
        if (!r.ok) throw Error('HTTP ' + r.status);
        const bytes = await r.arrayBuffer();
        const digest = await crypto.subtle.digest('SHA-256',bytes);
        const hex = Array.from(new Uint8Array(digest), b=>b.toString(16).padStart(2,'0')).join('');
        if (hex !== spec.indexes[path]) throw Error(t('Index digest mismatch','索引摘要不符'));
        return JSON.parse(new TextDecoder().decode(bytes));
      };
      const [papers,grades] = await Promise.all([read('papers.json'),read('reader/catalog.json')]);
      const byID = new Map(grades.papers.map(r=>[r.id,r.grades]));
      if (grades.schema_version !== 4 || byID.size !== spec.count || Object.keys(papers).length !== spec.count)
        throw Error('Index mismatch');
      const next = Object.entries(papers).map(([id,p])=>{
        const g = byID.get(id);
        if (!dimensions.every(([k])=>typeof g?.[k] === 'string') || !Array.isArray(p.modules)) throw Error('Incomplete record');
        const issues = Object.values(spec.findings?.[id]||{});
        const text = [key,label(key),id,origins.get(key+'/'+id),p.title,...(p.authors||[]),p.year,p.doi,p.arxiv_id,...p.modules,...Object.values(g)].join(' ').toLowerCase();
        return {key,id,p,grades:g,issues,text};
      });
      entries.push(...next);
      entries.sort((a,b)=>Number(b.p.year)-Number(a.p.year)||a.id.localeCompare(b.id)||a.key.localeCompare(b.key));
    }
    async function worker() {
      while (pending.length) {
        const key = pending.shift();
        try { await load(key); }
        catch (e) {
          const warning = node('p',label(key)+t(' · Unavailable · ',' · 暂时无法读取 · ')+e.message+'  ');
          warning.append(link(t('Retry','重试'),location.href));
          errorBox.append(warning);
        }
        remaining--;
        render();
      }
    }
    sync();
    render();
    await Promise.all(Array.from({length:3},worker));
  }

  return {catalog, registry, library, label, raw, detail, github, metadata, statuses, snapshot, reference, provenance};
};
