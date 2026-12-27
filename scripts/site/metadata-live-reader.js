// Read immutable, owner-scoped Metadata directly from the public repository.
// All data is inserted as text, not HTML. The page itself contains no research records.
(async () => {
  const root = document.querySelector('[data-live-reader]');
  if (!root) return;
  let base = new URL(root.dataset.metadataBase, document.baseURI);
  const locale = new URL(root.dataset.localeRoot, document.baseURI);
  const sourceBase = root.dataset.sourceBase;
  const domain = root.dataset.liveReader === 'domain-paper';
  let objects;
  let library, owner = 'Qatlib';
  const kind = root.dataset.liveReader, id = domain ? new URLSearchParams(location.search).get('id') : root.dataset.readerId;
  const zh = document.documentElement.lang.toLowerCase().startsWith('zh');
  const t = (en,cn) => zh ? cn : en;
  function fragment(offset=1) {
    try { return decodeURIComponent(location.hash.slice(offset)); }
    catch { return ''; }
  }
  // Keep the repository, commit and path fixed across transient Raw/CDN failures.
  async function fetchPinned(path,timeout=20000) {
    const url=new URL(path,document.baseURI);
    for (let attempt=1;attempt<=3;attempt++) {
      if (attempt>1) {
        await new Promise(resolve=>setTimeout(resolve,attempt===2?300:900));
        url.searchParams.set('attempt',String(attempt));
      }
      try {
        const response=await fetch(url,{signal:AbortSignal.timeout(timeout)});
        if (attempt===3 || ![500,502,503,504].includes(response.status)) return response;
      } catch (error) {
        if (attempt===3 || !['TypeError','TimeoutError'].includes(error.name)) throw error;
      }
    }
  }
  const fingerprint=async data=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',data)),
    b=>b.toString(16).padStart(2,'0')).join('');
  async function readIndex(url,expected,timeout=20000) {
    const response=await fetchPinned(url,timeout);
    if (!response.ok) throw Error('HTTP '+response.status);
    const bytes=await response.arrayBuffer();
    if (await fingerprint(bytes)!==expected) throw Error(t('Index digest mismatch','索引摘要不符'));
    return JSON.parse(new TextDecoder().decode(bytes));
  }
  const cache = new Map();
  function get(path) {
    if (!cache.has(path)) cache.set(path, fetchPinned(new URL(path, base)).then(r => {
      if (!r.ok) throw Error('Metadata HTTP ' + r.status + ': ' + path);
      return r.json();
    }).catch(e => {cache.delete(path); throw e;}));
    return cache.get(path);
  }
  function node(tag, value, cls) {
    const e = document.createElement(tag);
    if (value !== undefined && value !== null) e.textContent = String(value);
    if (cls) e.className = cls;
    return e;
  }
  function link(label, href, cls) {
    const a = node('a', label, cls);
    const target = new URL(href, document.baseURI);
    if (!['https:', 'http:'].includes(target.protocol)) return node('span', label, cls);
    a.href = target.href; return a;
  }
  const route = (path) => new URL(path, locale).href;
  function source(file) {
    const parts = file.split('/');
    if (parts.some(p=>!p || p==='.' || p==='..')) throw Error('Invalid source path');
    const path = parts.map(encodeURIComponent).join('/');
    if (!domain) return sourceBase + path;
    const spec = library.registry[owner];
    if (parts[0] === 'Qatlib') return library.github('Qatlib')+'/blob/'+spec.qatlib+'/'+path;
    if (parts[0] === owner) return library.github(owner)+'/blob/'+spec.code+'/'+path;
    throw Error('Unregistered source library');
  }
  const paperRoute = (paper, anchor='') => library ? library.detail(owner,paper,anchor) : route('papers/'+encodeURIComponent(paper)+'/'+(anchor?'#'+encodeURIComponent(anchor):''));
  const unitRoute = (level, owner) => route('units/'+encodeURIComponent(level)+'/'+encodeURIComponent(owner)+'/');
  const h = (text, anchor) => {const el=node('h2',text);if(anchor)el.id=anchor;return el;};
  const lines = (rows) => {const ul=node('ul');for(const row of rows){const li=node('li');li.append(row);ul.append(li);}return ul;};
  const empty = text => node('p',text,'mr-empty');
  const copyButton = (label,value) => {
    const b=node('button',label);b.type='button';b.dataset.copy=value;
    b.addEventListener('click',async()=>{try{await navigator.clipboard.writeText(value);b.textContent=t('Copied','已复制');setTimeout(()=>b.textContent=label,1200);}catch{b.textContent=t('Copy failed','复制失败');}});
    return b;
  };
  const stat = (count,label) => {const d=node('div',null,'mr-stat');d.append(node('strong',count),document.createTextNode(label));return d;};
  const stats = (rows) => {const d=node('div',null,'mr-stats');d.append(...rows.map(([count,label])=>stat(count,label)));return d;};
  const titled = (label,value) => {const p=node('p');p.append(node('strong',label+' '),document.createTextNode(value||''));return p;};
  const declarationLink = row => link(row.fqn,'#'+encodeURIComponent(row.fqn),'mr-fqn-link');
  const anchors = rows => lines(rows.map(declarationLink));
  // Preserve anchor URLs and all records while providing a persistent, accessible section index.
  function sectionLayout(labels) {
    const children=Array.from(root.children);
    const content=node('div',null,'mr-section-content');
    const side=node('aside',null,'mr-section-sidebar');
    const nav=node('nav',null,'mr-section-nav');nav.setAttribute('aria-label',t('On this page','本页导航'));
    side.append(node('div',t('On this page','本页导航'),'mr-section-caption'),nav);
    const sections=[], tabs=[];
    let current;
    function start(key,label,heading=null) {
      const section=node('section',null,'mr-section');
      section.dataset.readerSection=key;
      if(!heading)section.id=key;
      else section.append(heading);
      const tab=link(label,'#'+key,'mr-section-tab');
      tab.dataset.sectionTarget=key;
      nav.append(tab);tabs.push(tab);sections.push({key,section,anchor:heading||section});
      content.append(section);current=section;
    }
    start('overview',labels.overview||t('Overview','概览'));
    for(const child of children) {
      if(child.tagName==='H2'&&child.id&&Object.hasOwn(labels,child.id)) {
        start(child.id,labels[child.id],child);
      } else current.append(child);
    }
    root.replaceChildren(side,content);root.classList.add('mr-section-layout');
    const header=document.querySelector('.site-header');
    const measure=()=>{
      if(header)root.style.setProperty('--mr-header-offset',header.offsetHeight+'px');
      root.style.setProperty('--mr-tab-height',side.offsetHeight+'px');
    };
    measure();
    if(typeof ResizeObserver!=='undefined'){
      const observer=new ResizeObserver(measure);
      if(header)observer.observe(header);
      observer.observe(side);
    }

    let selected, navWidth;
    function active(key) {
      const tab=tabs.find(item=>item.dataset.sectionTarget===key);
      const width=nav.clientWidth;
      if (!tab || (tab===selected && width===navWidth)) return;
      selected?.removeAttribute('aria-current');
      selected=tab;
      navWidth=width;
      tab.setAttribute('aria-current','location');
      // A claim link can jump past several tabs. Move only the horizontal strip.
      if (nav.scrollWidth>width) {
        const box=nav.getBoundingClientRect(), target=tab.getBoundingClientRect();
        if (target.left<box.left) nav.scrollLeft+=target.left-box.left;
        else if (target.right>box.right) nav.scrollLeft+=target.right-box.right;
      }
    }
    let scheduled=false;
    function update() {
      scheduled=false;
      const sticky=document.querySelector('.site-header')?.getBoundingClientRect().bottom||0;
      const navBottom=matchMedia('(max-width: 850px)').matches?side.getBoundingClientRect().bottom:sticky;
      const threshold=Math.max(sticky,navBottom)+40;
      let current=sections[0];
      for(const item of sections)if(item.anchor.getBoundingClientRect().top<=threshold)current=item;else break;
      if(window.innerHeight+window.scrollY>=document.documentElement.scrollHeight-4) {
        const hash=fragment();
        const linked=sections.find(item=>item.key===hash&&item.anchor.getBoundingClientRect().top>=sticky&&item.anchor.getBoundingClientRect().top<innerHeight);
        current=linked||sections.at(-1);
      }
      active(current.key);
    }
    const requestUpdate=()=>{if(!scheduled){scheduled=true;requestAnimationFrame(update);}};
    window.addEventListener('scroll',requestUpdate,{passive:true});window.addEventListener('resize',requestUpdate,{passive:true});
    window.addEventListener('hashchange',requestUpdate);
    for(const tab of tabs)tab.addEventListener('click',event=>{
      if(event.button!==0||event.metaKey||event.ctrlKey||event.shiftKey||event.altKey)return;
      event.preventDefault();
      const key=tab.dataset.sectionTarget;
      if(location.hash!=='#'+key)history.pushState(null,'','#'+key);
      keepLanguageLinks();
      document.getElementById(key).scrollIntoView({behavior:'instant',block:'start'});
      active(key);requestUpdate();
    });
    active('overview');requestUpdate();
  }
  const dimensions = [
    ['math', t('Mathematical content','数学内容')],
    ['asymptotic', t('Asymptotic bounds','渐近复杂度')],
    ['circuit', t('Circuit realization','电路实现')],
    ['resource', t('Resource estimates','资源开销')],
  ];
  const gradeLabel = rank => rank === 'not_applicable' ? 'N/A' : rank;
  const evidenceLabels = {
    full: t('Full','完整覆盖'),
    equivalent: t('Equivalent','等价表述'),
    restricted: t('Restricted','受限情形'),
    partial_support: t('Partial support','部分支持'),
    generalization: t('Generalization','推广'),
  };
  function gradeBadge(rank) {
    const badge=node('span',gradeLabel(rank),'mr-grade');
    badge.dataset.grade=badge.textContent;
    badge.setAttribute('aria-label',t('Grade ','等级 ')+badge.textContent);
    return badge;
  }
  function evidenceItem(row) {
    const item=node('div');
    item.append(declarationLink(row));
    if(row.coverage)item.append(node('span',' · '+(evidenceLabels[row.coverage]||row.coverage),'mr-muted'));
    if(row.note)item.append(node('p',row.note));
    if(row.file)item.append(link(row.file,source(row.file),'mr-source'));
    return item;
  }
  function coverageCards(coverage,theorems,transfer) {
    const grades=node('div',null,'mr-grades');
    const notes=new Map(theorems.map(row=>[row.fqn,row.note]));
    for(const [dim,title] of dimensions) {
      const g=coverage[dim],card=node('article',null,'mr-card');
      card.dataset.dimension=dim;
      const head=node('div',null,'mr-grade-header');
      head.append(node('h3',title),gradeBadge(g.rank));card.append(head);
      if(g.rank==='not_applicable'){card.append(node('p',g.reason));}
      else {
        // Keep the reviewer's combined scope and gap assessment intact.
        const rows=g.covered_by||[];
        const example=rows[0];
        if(g.rank==='D') {
          const meaning=node('p',t('D indicates insufficient formal coverage here. ',
            'D 表示本仓对这一维度的形式化覆盖不足。'));
          meaning.append(link(t('Errors in the paper are assessed separately under Findings.',
            '论文原文是否有误，见独立核查的勘误记录。'),'#errata'));
          card.append(meaning);
        }
        const prior=transfer?.externalCoverage?.[dim];
        if(prior && g.rank==='D' && !rows.length) {
          const source=node('div',null,'mr-external-coverage');
          source.append(titled(t('Original Qatlib grade','原主库评级'),gradeLabel(prior.rank)));
          source.append(node('p',t('All supporting proofs are in other libraries.','原评级的证明证据均由其他库提供。')),
            lines(prior.witnesses.map(old=>{
              const [repo,paper,fqn]=transfer.providers[old];
              const proof=link([repo,paper,fqn.split('.').at(-1)].join(' · '),library.detail(repo,paper,fqn));
              proof.title=fqn;
              return proof;
            })));
          card.append(source);
        } else if(example) {
          const note=example.note||notes.get(example.fqn);
          if(note)card.append(titled(t('Proved scope (example)','已证范围示例'),note));
          const declaration=titled(t('Representative declaration','代表声明'));
          declaration.append(declarationLink(example));
          card.append(declaration);
        } else card.append(empty(t('No declaration linked for this dimension.','此维度没有关联声明。')));
        card.append(titled(t('Target','原文目标'),g.target),titled(t('Scope and gaps','已证范围与缺口'),g.boundary));
        if(rows.length) {
          const evidence=node('details',null,'mr-grade-evidence');
          evidence.append(node('summary',t('All evidence','完整证据')+' ('+rows.length+')'),lines(rows.map(evidenceItem)));
          card.append(evidence);
        }
      }
      grades.append(card);
    }
    return grades;
  }
  function objectSection(scope) {
    if(!objects)return;
    const heading=h(t('Definitions','定义'),'definitions');
    const count=node('span','…','qo-total');
    heading.append(count);
    const holder=node('div',null,'qo-objects');
    root.append(heading,holder);
    objects.mount(scope+'/'+id,holder,count);
  }
  function theoremCard(row, owner) {
    const details=node('details',null,'mr-item mr-theorem');
    details.id=row.fqn;details.dataset.theoremFqn=row.fqn;
    const summary=node('summary');summary.append(node('span',row.fqn,'mr-theorem-name'));
    const note=row.note||row.statement, noteType=row.note_source||'formal_statement';
    const label=noteType==='curated_note'?t('Note · curated description','整理说明'):noteType==='formal_statement'?t('Note · formal statement','形式化陈述'):t('Note','说明');
    const n=node('span',null,'mr-theorem-note');n.dataset.theoremNoteSource=noteType;
    n.append(node('strong',label+': '),document.createTextNode(note.length>280?note.slice(0,280).trimEnd()+'…':note));
    summary.append(n);
    const refs=node('span',null,'mr-theorem-relations');refs.append(node('strong',t('Related: ','关联 ')));
    for(const rel of row.paper_links||[]) {
      const keys=[...(rel.claims||[]).map(k=>[k,'Claim','claim']),...(rel.supplemental?[[rel.supplemental,'Supplemental Result','supp']]:[])];
      for(const [key,label,cls] of keys) {
        const a=link((rel.paper_id===owner?'':rel.paper_id+' · ')+label+' '+key,rel.paper_id===owner?'#'+key:paperRoute(rel.paper_id,key),'mr-pill '+cls);
        a.dataset.theoremRelation=cls;refs.append(a);
      }
    }
    if(refs.children.length===1)refs.append(node('span',t('No linked Paper Claim or Supplemental Result','暂无关联的原文声明或补充结果'),'mr-muted'));
    summary.append(refs);details.append(summary);
    const target=node('div');target.dataset.theoremDetail='';details.append(target);
    details.addEventListener('toggle',()=>{
      if(!details.open||target.childNodes.length)return;
      target.append(node('p',row.module+' · '+row.file,'mr-muted'));
      const actions=node('div',null,'mr-actions');actions.append(copyButton(t('Copy import','复制 import'),'import '+row.module),copyButton(t('Copy #check','复制 #check'),'#check '+row.fqn),copyButton(t('Copy statement','复制陈述'),row.statement),link(t('Lean source','Lean 源码'),source(row.file)));
      target.append(actions);
      if(note.length>280){const full=node('div',null,'mr-theorem-note');full.append(node('strong','Full Note: '),document.createTextNode(note));target.append(full);}
      const pre=node('pre',null,'mr-statement');pre.append(node('code',row.statement));target.append(pre);
      objects?.theorem(row.fqn,target);
    });
    return details;
  }
  function relations(rows,papers,units,localKeys) {
    return lines((rows||[]).map(r=>{
      const t=r.target;
      let a;
      if(localKeys.has(t))a=link(t,'#'+t);
      else if(papers[t])a=link(t,paperRoute(t));
      else if(units[t])a=domain ? link(t, new URL('units/'+encodeURIComponent(units[t].level)+'/'+encodeURIComponent(t)+'.json',base)) : link(t,unitRoute(units[t].level,t));
      else if(library?.reference(t))a=link(t.split('/').pop(),library.reference(t));
      else if(t.includes(':')&&papers[t.split(':')[0]])a=link(t,paperRoute(...t.split(':',2)));
      else a=node('span',t);
      const d=node('span');d.append(a,document.createTextNode(' · '+r.kind+(r.note?' · '+r.note:''))); return d;
    }));
  }
  function theoremList(rows,owner) {
    const section=node('div',null,'qt-theorems');
    if (!rows.length) {section.append(empty(t('No indexed theorems.','暂无已索引定理。')));return section;}
    const search=node('input');
    search.type='search';
    search.placeholder=t('Filter by module, theorem name or note','按模块、定理名或说明筛选');
    search.setAttribute('aria-label',search.placeholder);
    const status=node('p',null,'mr-muted qt-status');
    status.setAttribute('role','status');
    const tree=node('div',null,'qt-module-tree');
    const groups=new Map();
    for (const row of rows) {
      const key=row.module||t('Other declarations','其他声明');
      if (!groups.has(key)) groups.set(key,[]);
      groups.get(key).push(row);
    }
    const branches=[];
    for (const [module,items] of [...groups].sort(([a],[b])=>a.localeCompare(b))) {
      const folder=node('details',null,'qt-module');
      const head=node('summary'), total=node('small');
      head.append(node('code',module),total);
      folder.append(head);
      folder.id='module-'+module;
      folder.dataset.modulePath=module;
      folder.open=groups.size===1;
      const leaves=items.map(row=>{
        const card=theoremCard(row,owner);
        folder.append(card);
        return {card,text:[row.module,row.fqn,row.note].join(' ').toLowerCase()};
      });
      tree.append(folder);
      branches.push({folder,total,leaves});
    }
    const filter=()=>{
      const q=search.value.trim().toLowerCase();
      let count=0,modules=0;
      for (const {folder,total,leaves} of branches) {
        let n=0;
        for (const {card,text} of leaves) {
          card.hidden=!text.includes(q);
          if(!card.hidden)n++;
        }
        total.textContent=n;
        folder.hidden=n===0;
        if (n) modules++;
        if (q) folder.open=n>0;
        count+=n;
      }
      status.textContent=modules+t(' modules',' 个模块')+' · '+count+' / '+rows.length+t(' theorems',' 条定理');
    };
    search.oninput=filter;filter();
    const reveal=()=>{
      if (!location.hash) return;
      const target=document.getElementById(fragment());
      if (!target || !tree.contains(target)) return;
      if (target.hidden || target.closest('.qt-module').hidden) { search.value='';filter(); }
      target.closest('.qt-module').open=true;
      target.open=true;
      target.scrollIntoView({behavior:'instant',block:'start'});
    };
    window.addEventListener('hashchange',reveal);
    section.append(search,status,tree);
    return section;
  }
  // Follow the pinned v4 SHA-256 partition only on explicit exact-name lookup.
  function exactLookup(units,initial,remember) {
    const pane=node('details',null,'qt-lookup');
    const form=node('form'), field=node('input'), submit=node('button',t('Find theorem','查找定理'));
    const summary=node('summary',t('Know the full Lean name?','按完整 Lean 名称查找定理'));
    const output=node('div');
    output.setAttribute('role','status');
    field.type='search'; field.required=true; field.spellcheck=false;
    field.name='fqn'; field.placeholder=t('Fully qualified theorem name (FQN)','定理的完整限定名（FQN）');
    field.setAttribute('aria-label',field.placeholder);
    form.append(field,submit);
    pane.append(summary,form,output);
    const read=(path,expected)=>readIndex(new URL(path,base),expected,30000);
    let descriptor, last;
    form.addEventListener('submit',async event=>{
      event.preventDefault();
      const name=field.value.trim().replace(/^#check\s+/,'');
      if (!name || submit.disabled) return;
      remember(name);
      submit.disabled=true;
      output.replaceChildren(node('p',t('Looking up the declaration…','正在检索声明…'),'mr-muted'));
      try {
        descriptor ??= await read('theorems.json',root.dataset.theoremDigest);
        let entries=descriptor;
        if (descriptor.format==='qatlib-theorem-shards-v1') {
          const prefix=(await fingerprint(new TextEncoder().encode(name)))[0];
          const shard=descriptor.shards.find(s=>s.prefix===prefix);
          if (descriptor.schema_version!==4 || shard?.file!=='theorems/'+prefix+'.json') throw Error('Invalid index');
          if (last?.path!==shard.file) last={path:shard.file,entries:await read(shard.file,shard.sha256)};
          entries=last.entries;
        }
        if (!Object.hasOwn(entries,name)) {
          output.replaceChildren(empty(t('No exact match in this Qatlib release.','本版 Qatlib 主库中没有完全匹配的声明。')));
          return;
        }
        const hit=entries[name], actions=node('div',null,'mr-links');
        const anchor='#'+encodeURIComponent(name);
        if (Object.hasOwn(units,hit.unit_id)) actions.append(link(hit.unit_id,unitRoute(units[hit.unit_id].level,hit.unit_id)+anchor));
        for (const id of new Set((hit.paper_links||[]).map(x=>x.paper_id))) {
          actions.append(link(id,paperRoute(id,name)));
        }
        const card=theoremCard({...hit,fqn:name},null);
        card.open=true;
        output.replaceChildren(actions,card);
      } catch (error) {
        output.replaceChildren(empty(t('Lookup unavailable. Retry. ','检索失败，请重试。')+error.message));
      } finally {
        submit.disabled=false;
      }
    });
    if (initial!==null) {
      pane.open=true;
      field.value=initial;
      if (initial) queueMicrotask(()=>form.requestSubmit());
    }
    return pane;
  }
  function topicLink(level,topic='') {
    const params=new URLSearchParams({level});
    if (topic) params.set('topic',topic);
    return route('units.html?'+params);
  }
  function topicTrail(level,topic) {
    const trail=node('nav',null,'qt-trail');
    trail.setAttribute('aria-label',t('Module path','模块路径'));
    trail.append(link(level,topicLink(level)));
    const path=(topic||'').split('.').filter(Boolean);
    path.forEach((part,i)=>trail.append(link(part,topicLink(level,path.slice(0,i+1).join('.')))));
    return trail;
  }
  function unitsCatalog(units,domainLabels) {
    const query=new URLSearchParams(location.search);
    const levels=['Foundations','Concepts'];
    const entries=Object.entries(units).map(([id,row])=>({
      id, row, topic:row.topic||'', level:row.level,
      text:[id,row.title,row.topic,...row.domains].join(' ').toLowerCase()
    })).sort((a,b)=>levels.indexOf(a.level)-levels.indexOf(b.level)
      || a.topic.localeCompare(b.topic) || a.id.localeCompare(b.id));
    const branches=new Map(levels.map(level=>[level,new Map()]));
    for (const {level,topic} of entries) {
      if (!topic) continue;
      const family=topic.split('.')[0];
      if (!branches.get(level).has(family)) branches.get(level).set(family,new Set());
      branches.get(level).get(family).add(topic);
    }
    const header=node('header',null,'qt-header'), text=node('div');
    text.append(node('span','QATLIB  /  '+(root.dataset.releaseTag||root.dataset.publicCommit.slice(0,8)),'qt-kicker'),
      node('h1',t('Module tree','模块树')));
    header.append(text,link(t('Paper library →','论文库 →'),route('papers.html'),'qt-jump'));
    const layout=node('div',null,'qt-layout'), sidebar=node('nav',null,'qt-side');
    sidebar.setAttribute('aria-label',t('Subject tree','学科分类树'));
    const drawer=node('details',null,'qt-drawer'), nav=node('div',null,'qt-menu');
    drawer.open=!matchMedia('(max-width:800px)').matches;
    drawer.append(node('summary',t('Browse subjects','浏览学科分类')),nav);
    sidebar.append(drawer);
    const results=node('section',null,'qt-results'), filters=node('div',null,'mr-filter');
    const status=node('p',null,'mr-muted qt-status'), cards=node('div',null,'qt-results-list');
    status.setAttribute('role','status');
    function field(key,label,options) {
      const holder=node('label',label), input=node(options?'select':'input');
      input.dataset.readerFilter=key;
      if (options) {
        for (const [value,title] of options) input.add(new Option(title,value));
        if (options.some(([v])=>v===query.get(key))) input.value=query.get(key);
      } else {
        input.type='search';
        input.value=query.get('q')||'';
        input.placeholder=root.dataset.moduleRoutes
          ? t('Module, import, file path, topic or unit ID','模块名、import、文件路径、主题或单元 ID')
          : t('Topic, title or unit ID','主题、标题或单元 ID');
        input.spellcheck=false;
      }
      holder.append(input); filters.append(holder);
      return input;
    }
    const search=field('search',root.dataset.moduleRoutes?t('Search modules','搜索模块'):t('Search units','搜索单元'));
    const level=field('level',t('Layer','层级'),[['',t('All layers','全部层级')],...levels.map(k=>[k,k])]);
    const domainIDs=[...new Set(entries.flatMap(e=>e.row.domains))].sort();
    const domain=field('domain',t('Domain','领域'),[['',t('All domains','全部领域')],
      ...domainIDs.map(id=>[id,id])]);
    domainLabels.then(labels=>{
      if (!labels) {
        filters.after(node('p',t('Domain labels unavailable. Showing domain IDs.',
          '暂时无法读取领域名称，当前显示领域 ID。'),'mr-muted'));
        return;
      }
      for (const option of domain.options) {
        if (labels.has(option.value)) option.textContent=labels.get(option.value);
      }
    });
    const initial=query.get('topic')||'';
    let fqn=query.get('fqn');
    let selected=entries.some(r=>r.level===level.value && (r.topic===initial || r.topic.startsWith(initial+'.'))) ? initial : '';
    const paths=[], layers=new Map();
    const choose=(key,topic='')=>{
      const params=new URLSearchParams();
      if (key) params.set('level',key);
      if (topic) params.set('topic',topic);
      if (domain.value) params.set('domain',domain.value);
      if (search.value) params.set('q',search.value);
      if (fqn!==null) params.set('fqn',fqn);
      return route('units.html'+(params.size?'?'+params:''));
    };
    function branch(holder,label,key='',topic='') {
      const a=link('',choose(key,topic),'qt-path');
      const badge=node('span');
      a.append(node('span',label),badge);
      a.dataset.topicPath=[key,topic].filter(Boolean).join('.');
      a.onclick=event=>{
        if (event.button || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
        event.preventDefault();level.value=key;selected=topic;
        if (matchMedia('(max-width:800px)').matches) drawer.open=false;
        render();
        results.scrollIntoView({block:'start'});
      };
      holder.append(a);
      paths.push({key,topic,a,badge});
    }
    branch(nav,t('All units','全部单元'));
    for (const [key,families] of branches) {
      const section=node('div',null,'qt-layer');
      branch(section,key,key);
      const group=node('div',null,'qt-children');
      for (const [family,topics] of families) {
        const folder=node('details'), title=node('summary',family);
        const children=node('div',null,'qt-children');
        folder.append(title,children);
        branch(children,t('All ','全部 ')+family,key,family);
        for (const topic of topics) if (topic!==family) branch(children,topic.slice(family.length+1),key,topic);
        group.append(folder);
      }
      section.append(group);nav.append(section);
      layers.set(key,group);
    }
    nav.append(link('Papers →',route('papers.html'),'qt-path qt-papers'));
    // Fetch one navigational asset on demand. A Unit can own modules outside its topic directory.
    const notice=node('div',null,'mr-muted');
    let modules, loading=false, failed=false;
    async function loadModules() {
      loading=true;
      failed=false;
      notice.replaceChildren();
      try {
        const index=await readIndex(root.dataset.moduleRoutes,root.dataset.moduleDigest);
        if (index.code!==root.dataset.publicCommit || index.metadata!==root.dataset.coreMetadata ||
            entries.length!==Object.keys(index.units).length || entries.some(e=>!Array.isArray(index.units[e.id])))
          throw Error(t('Module index version mismatch','模块索引版本不符'));
        modules=new Map(entries.map(({id})=>[id,index.units[id].map(name=>({name,key:name.toLowerCase()}))]));
      } catch (error) {
        failed=true;
        const retry=node('button',t('Retry','重试'));
        retry.onclick=loadModules;
        notice.append(t('Module index unavailable. Searching unit details only. ','模块索引不可用，当前仅搜索单元信息。'),
          error.message+' ',retry);
      }
      loading=false;
      render();
    }
    function unitCard({id,row,hits}) {
      const destination=unitRoute(row.level,id);
      const a=link('',destination,hits.length?'qt-unit-title':'qt-unit');
      a.dataset.readerItem=id;
      a.append(node('code',id),node('span',row.title));
      if (!hits.length) return a;
      const card=node('article',null,'qt-unit');
      const moduleLink=({name})=>link(name,destination+'#import-'+encodeURIComponent(name),'qt-import');
      card.append(a,...hits.slice(0,2).map(moduleLink));
      if (hits.length>2) {
        const more=node('details');
        more.append(node('summary',(hits.length-2)+t(hits.length===3?' more module':' more modules',' 个其他模块')));
        more.ontoggle=()=>{
          if (more.open && more.childElementCount===1) more.append(...hits.slice(2).map(moduleLink));
        };
        card.append(more);
      }
      return card;
    }
    function render() {
      const term=search.value.trim().toLowerCase();
      const exact=/^(?:public\s+)?import\s+|\.lean$/.test(term);
      const path=term.replace(/^(?:public\s+)?import\s+/,'').replace(/\\/g,'/')
        .replace(/^\.\//,'').replace(/\.lean$/,'').replaceAll('/','.');
      if (path && root.dataset.moduleRoutes && !modules && !loading && !failed) loadModules();
      const filtered=[];
      for (const entry of entries) {
        if (domain.value && !entry.row.domains.includes(domain.value)) continue;
        const hits=path && modules ? modules.get(entry.id).filter(({key})=>
          exact ? key===path || key.endsWith('.'+path) : key.includes(path)) : [];
        if (hits.length || entry.text.includes(term)) filtered.push({...entry,hits});
      }
      const matches=(e,key,topic)=>(!key||e.level===key)&&(!topic||e.topic===topic||e.topic.startsWith(topic+'.'));
      for (const [key,group] of layers) group.hidden=!!level.value && key!==level.value;
      for (const {a,badge,key,topic} of paths) {
        const count=filtered.filter(e=>matches(e,key,topic)).length;
        badge.textContent=count;
        a.href=choose(key,topic);
        if (key===level.value && topic===selected) {
          a.setAttribute('aria-current','page');
          if (topic) a.closest('details').open=true;
        } else a.removeAttribute('aria-current');
        if (topic && !topic.includes('.')) a.closest('details').hidden=!count;
      }
      const rows=filtered.filter(e=>matches(e,level.value,selected));
      const groups=new Map();
      cards.replaceChildren();
      for (const entry of rows) {
        const {row}=entry;
        const path=row.level+'.'+(row.topic||'');
        if (!groups.has(path)) {
          const grid=node('div',null,'qt-units');
          cards.append(topicTrail(row.level,row.topic),grid);
          groups.set(path,grid);
        }
        groups.get(path).append(unitCard(entry));
      }
      if (!rows.length && !loading) cards.append(empty(t('No matching units.','没有匹配的单元。')));
      const hits=rows.reduce((total,row)=>total+row.hits.length,0);
      status.textContent=loading && path ? t('Checking module names…','正在检索模块名…')
        : rows.length+' / '+entries.length+t(' units',' 个单元')
        + (hits?'  ·  '+hits+t(hits===1?' matching module':' matching modules',' 个匹配模块'):'')
        + (level.value?'  ·  '+[level.value,selected].filter(Boolean).join('.'):'');
      history.replaceState(null,'',choose(level.value,selected));
      keepLanguageLinks();
    }
    search.oninput=domain.onchange=render;
    level.onchange=()=>{selected='';render();};
    results.append(filters,notice);
    if (objects) results.append(objects.lookup());
    else results.append(node('p',t('Definition lookup is unavailable for this release. Browse units or look up a theorem by its full Lean name.',
      '本版暂不提供定义检索。可浏览单元，或用完整 Lean 名称查找定理。'),'mr-muted'));
    if (root.dataset.theoremDigest) results.append(exactLookup(units,fqn,name=>{
      fqn=name;
      history.replaceState(null,'',choose(level.value,selected));
      keepLanguageLinks();
    }));
    results.append(status,cards);
    layout.append(sidebar,results);
    root.classList.add('qt-browser');
    root.replaceChildren(header,layout);
    render();
  }
  function catalogCoverage(grades) {
    const list=node('dl',null,'mr-catalog-grades');
    for(const [dim,title] of dimensions) {
      const row=node('div'), value=node('dd');
      row.dataset.dimension=dim;
      value.append(gradeBadge(grades[dim]));
      row.append(node('dt',title),value);
      list.append(row);
    }
    return list;
  }
  function gradeOptions() {
    const bands=['A','B','C','D'];
    return [
      ['',t('All grades','全部等级')],
      ...bands.map(b=>['band:'+b,t(b+' band',b+' 主档')+' ('+b+'+, '+b+', '+b+'-)']),
      ...bands.flatMap(b=>[b+'+',b,b+'-'].map(g=>[g,t('Exactly ','精确等级 ')+g])),
      ['not_applicable',gradeLabel('not_applicable')],
    ];
  }
  function matchesGrade(grades,dimension,grade) {
    if(!grade)return true;
    return dimensions.some(([key])=>{
      if(dimension&&key!==dimension)return false;
      const rank=grades[key];
      return grade.startsWith('band:') ? rank[0]===grade.slice(5) : rank===grade;
    });
  }
  function keepLanguageLinks() {
    for (const link of document.querySelectorAll('.lang-options a')) {
      const url=new URL(link.href);
      url.search=location.search;
      url.hash=location.hash;
      link.href=url;
    }
  }
  function catalog(papers,grades) {
    const rows=papers;
    const filters=node('div',null,'mr-filter'), cards=node('div',null,'mr-catalog'), status=node('p',null,'mr-muted');
    function input(name,label,options) {
      const holder=node('label',label), control=node(options?'select':'input');
      control.dataset.readerFilter=name;
      if(options)for(const [value,text] of options) {
        const option=node('option',text);option.value=value;control.append(option);
      } else control.type='search';
      holder.append(control);filters.append(holder);return control;
    }
    const search=input('search',t('Search','搜索'));
    const query=new URL(location.href).searchParams;
    search.value=query.get('q')||'';
    const dimension=input('dimension',t('Coverage dimension','覆盖维度'),[['',t('Any dimension','任一维度')],...dimensions]);
    const grade=input('grade',t('Coverage grade','覆盖等级'),gradeOptions());
    const matches=key=>matchesGrade(grades[key],dimension.value,grade.value);
    const all=Object.entries(rows).sort(([a],[b])=>a.localeCompare(b)).map(([key,row])=>{
      const a=link('',paperRoute(key));a.dataset.readerItem='';
      const info=[row.year,row.claims+t(' claims',' 条原文声明'),row.theorems+t(' theorems',' 条定理'),row.supplemental_results+t(' supplemental',' 项补充结果')];
      const summary=node('p',null,'mr-muted mr-catalog-summary');
      for(const part of info)summary.append(node('span',part));
      a.append(node('span',key,'mr-pill'),node('h3',row.title),summary);
      const terms=[key,row.title,...(row.authors||[]),row.year];
      a.append(catalogCoverage(grades[key]));
      terms.push(...dimensions.map(([dim])=>gradeLabel(grades[key][dim])));
      cards.append(a);return {a,key,text:terms.join(' ').toLowerCase()};
    });
    const apply=()=>{
      let n=0;
      const q=search.value.trim().toLowerCase();
      for(const {a,key,text} of all) {
        a.hidden=!text.includes(q)||!matches(key);
        if(!a.hidden)n++;
      }
      status.textContent=n+' / '+all.length;
    };
    status.setAttribute('role','status');
    search.addEventListener('input',apply);
    filters.addEventListener('change',apply);
    root.replaceChildren(node('h1',t('Papers','论文')),filters,status,cards);apply();
  }
  function moduleBuild(modules,rows) {
    const selector=node('select');
    selector.setAttribute('aria-label',t('Lean module','选择 Lean 模块'));
    const area=node('div',null,'pl-commands');
    const content=node('div',null,'pl-commands');
    for (const m of new Set(modules)) {
      if (/^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(m) &&
          ['Qatlib', owner].includes(m.split('.')[0])) selector.add(new Option(m,m));
    }
    if (!selector.length) return empty(t('No indexed build target.','暂无已索引的构建目标。'));
    // A pre-transfer fragment can name a domain module or a retained core leaf.
    // Resolve only verified targets from this paper and the paired core manifest.
    if (location.hash.startsWith('#module-')) {
      const old=fragment(8);
      const transfer=library.provenance(owner,id);
      const prefix='Qatlib.Papers.'+transfer?.original+'.';
      const moved=transfer && old.startsWith(prefix) ? owner+'.Papers.'+id+'.'+old.slice(prefix.length) : '';
      const target=modules.includes(old) ? old : moved;
      if (target && Array.from(selector.options).some(o=>o.value===target)) {
        selector.value=target;
        const anchor=rows.some(row=>row.module===target) ? 'module-'+target : 'build';
        history.replaceState(null,'','#'+encodeURIComponent(anchor));
        keepLanguageLinks();
      }
    }
    function selectModule() {
      const m=selector.value, core=m.startsWith('Qatlib.');
      const spec=library.registry[owner];
      const checkout=core ? spec.qatlib : spec.code;
      const name=core ? 'Qatlib' : owner;
      const commands = core ? ['lake exe get_cache --plan '+m,'lake exe get_cache --only '+m] :
        ['python3 -B scripts/check.py plan --target '+m,'python3 -B scripts/check.py cache --target '+m];
      commands.push('lake build +'+m);
      const cmd=commands.join('\n');
      const pre=node('pre',null,'mr-statement');
      pre.append(node('code',cmd));
      const actions=node('div',null,'mr-actions');
      actions.append(copyButton(t('Copy import','复制 import'),'import '+m),
        copyButton(t('Copy commands','复制构建命令'),cmd),
        link(t('Lean source','Lean 源码'),source(m.replaceAll('.','/')+'.lean')));
      const location=node('div',null,'mr-links');
      location.append(link(name+' · '+checkout.slice(0,10),library.github(name)+'/tree/'+checkout),
        node('span',spec.lean.split(':').pop()+' · Qatlib '+spec.version,'mr-muted'));
      content.replaceChildren(location,pre,actions);
    }
    selector.addEventListener('change',selectModule);
    area.append(node('p',t('From the indicated checkout, inspect the import closure, fetch its cache and build the selected module.',
      '在下方标明的仓库版本根目录，依次查看依赖闭包、取回缓存、构建选中的模块。')),selector,content);
    selectModule();
    return area;
  }

  // Restrict typesetting to prose fields. Theorem types, identifiers, copy actions
  // and source links always use the original declaration data.
  function paperMath(actions) {
    if (!window.katex || !window.MathMLElement || !CSS.supports('display','math')) return;
    const formulas=[];
    const fields=root.querySelectorAll(
      '.mr-paper-summary, .mr-grades p, [data-key] > p, .mr-binding-note, .pl-evidence > p');
    for (const field of fields) {
      for (const text of Array.from(field.childNodes)) {
        if (text.nodeType!==Node.TEXT_NODE || !text.data.includes('$')) continue;
        const value=text.data, result=document.createDocumentFragment();
        let start=null, cursor=0;
        for (const match of value.matchAll(/\\\$|\$\$?/g)) {
          const delimiter=match[0];
          if (delimiter.startsWith('\\')) continue;
          if (!start) { start=match; continue; }
          if (start[0]!==delimiter) { start=null; continue; }
          const i=start.index, end=match.index+delimiter.length;
          start=null;
          const body=value.slice(i+delimiter.length,match.index);
          if (!body.trim() || body.length>1600 || /[\u0000-\u0008\u000b\u000c\u000e-\u001f\ufffd]/.test(body)) continue;
          const block=delimiter==='$$';
          const math=node('span',null,block?'mr-formula mr-display':'mr-formula');
          let blocked=false;
          try {
            window.katex.render(body,math,{
              output:'mathml',displayMode:block,strict:'error',throwOnError:true,
              maxSize:12,maxExpand:128,trust:()=>{blocked=true;return false;}
            });
          } catch { continue; }
          if (blocked || !math.querySelector('math') || math.querySelector('merror,[href]')) continue;
          const literal=document.createTextNode(value.slice(i,end));
          formulas.push({math,literal});
          result.append(value.slice(cursor,i),math);
          cursor=end;
        }
        if (cursor) {
          result.append(value.slice(cursor));
          text.replaceWith(result);
        }
      }
    }
    if (!formulas.length) return;
    const button=node('button',t('Show TeX','显示 TeX 原文'),'mr-tex-toggle');
    button.type='button';
    let source=false;
    button.addEventListener('click',()=>{
      source=!source;
      for (const {math,literal} of formulas) {
        if (source) math.replaceWith(literal);
        else literal.replaceWith(math);
      }
      button.textContent=source?t('Show formulas','显示公式'):t('Show TeX','显示 TeX 原文');
    });
    actions.append(button);
  }

  const findingKinds = {
    counterexample:t('Counterexample','反例'),boundary:t('Boundary','适用边界'),
    typo:t('Typo','笔误'),superseded:t('Superseded','已被更新')
  };
  function findingStatuses() {
    return library?.statuses || {
      confirmed:t('Confirmed','已确认'), documented:t('Documented','仅记录'), no_defect:t('No defect','核查无误')
    };
  }

  function findingsSection(p, keys) {
    const statuses=findingStatuses();
    root.append(h(t('Findings','论文勘误'),'errata'));
    if (library) {
      const repo=library.metadata(owner), spec=library.registry[owner];
      if (spec.findings) {
        const tracked=spec.findings[p.id] || {};
        if (p.errata.length!==Object.keys(tracked).length ||
            p.errata.some(e=>tracked[e.id]!==e.assessment.status)) throw Error('Findings index mismatch');
      }
      const path='metadata/papers/'+encodeURIComponent(p.id)+'.json';
      const file=repo+'/blob/'+spec.revision+'/'+path;
      const issue=new URL(repo+'/issues/new');
      issue.searchParams.set('title','Source finding · '+p.id);
      issue.searchParams.set('body',[p.title,file,p.source.url,p.source.version || p.source.edition,
        '', 'Affected claim and location in this edition', '', 'Observation and supporting evidence',
        '', 'Suggested correction or boundary'].filter(x=>x!=null).join('\n'));
      const actions=node('div',null,'mr-links');
      actions.append(link(t('View paper metadata','查看论文 Metadata'),file),
        link(t('Report a finding ↗','提交核查线索 ↗'),issue));
      root.append(actions,node('p',t('Reviewed findings live in this paper’s errata field. An empty list makes no claim about correctness.',
        '核查结果保存在该论文文件的 errata 字段中。暂无记录不代表原文无误。'),'mr-muted'));
    }
    if (!p.errata.length) root.append(empty(t('No findings recorded.','暂无勘误记录。')));
    for (const e of p.errata) {
      keys.add(e.id);
      const card=node('article',null,'mr-item pl-evidence');
      card.id=e.id;
      const head=node('div',null,'mr-meta');
      head.append(link(e.id,'#'+e.id),node('span',findingKinds[e.classification]||e.classification),
        node('span',statuses[e.assessment.status], 'mr-pill '+(e.assessment.status==='confirmed'?'err':'claim')));
      card.append(head,node('p',e.summary),titled(t('Source location','原文定位'),e.source.locator),
        titled(t('Assessment','核查依据'),e.assessment.basis));
      const refs=node('div',null,'mr-links');
      for (const k of e.claims) refs.append(link(k,'#'+k,'mr-pill claim'));
      for (const [i,url] of e.source.evidence_urls.entries()) refs.append(link(t('Evidence ','证据 ')+(i+1)+' ↗',url));
      card.append(refs);
      if (e.repair) card.append(titled(t('Source repair','原文修正'),
        [e.repair.status,e.repair.target,e.repair.locator].filter(Boolean).join(' · ')));
      for (const edge of e.propagation||[]) {
        const item=node('div',null,'mr-links');
        const [target,anchor]=edge.target.split(':');
        item.append(link(edge.target,paperRoute(target,anchor)),node('span',edge.kind),
          link(edge.locator,edge.evidence_url));
        card.append(item);
      }
      if (e.lean_evidence?.length) card.append(anchors(e.lean_evidence));
      root.append(card);
    }
  }

  async function paperPage(papers,units) {
    if (!Object.hasOwn(papers,id) || !/^[A-Za-z0-9_]+$/.test(id)) throw Error('Unknown Paper');
    const [p,view]=await Promise.all([get('papers/'+encodeURIComponent(id)+'.json'),get('reader/papers/'+encodeURIComponent(id)+'.json')]);
    if(p.id!==id||view.id!==id)throw Error('Paper identity mismatch');
    const rows=view.theorems;
    document.title = p.title + ' — ' + owner;
    const breadcrumb=node('div',null,'mr-links');
    breadcrumb.append(link(t('Papers','论文'),route('papers.html')));
    if(library) breadcrumb.append(node('span','/'),link(library.label(owner),route('papers.html?repo='+owner)),
        link(t('Findings · ','勘误 · ')+p.errata.length,'#errata'),
        link(t('Build a module','按模块编译'),'#build'));
    root.replaceChildren(breadcrumb,node('h1',p.title),node('p',p.authors.join(', ')+' · '+p.year+(p.venue?' · '+p.venue:'')),node('p',p.summary||'','mr-paper-summary'));
    const transfer=library?.provenance(owner,id);
    if (library) {
      const pin=library.snapshot(owner);
      if (transfer) pin.append(link(t('Original record · ','原始记录 · ')+transfer.original,transfer.url));
      root.append(pin);
    }
    const refs=node('div',null,'mr-links');
    if(p.doi)refs.append(link('DOI','https://doi.org/'+p.doi));
    if(p.arxiv_id)refs.append(link('arXiv','https://arxiv.org/abs/'+p.arxiv_id));
    if(p.source.url)refs.append(link(t('Pinned source','固定版原文'),p.source.url));
    for(const s of p.source.supplements||[])refs.append(link(s.title||'Supplement',s.url));
    root.append(refs,node('p',[p.source.kind,p.source.version,p.source.edition,p.source.commit,p.source.sha256].filter(Boolean).join(' · '),'mr-muted mr-source'));
    const map=new Map(), findings=new Map();
    for (const binding of p.theorem_bindings) {
      const targets=binding.supplemental ? [...binding.claims,binding.supplemental] : binding.claims;
      for (const key of targets) {
        if (!map.has(key)) map.set(key,[]);
        map.get(key).push(binding);
      }
    }
    for (const finding of p.errata) {
      for (const key of finding.claims) {
        if (!findings.has(key)) findings.set(key,[]);
        findings.get(key).push(finding);
      }
    }
    root.append(stats([[p.claims.length,t('Claims','原文声明')],[p.claims.filter(c=>map.has(c.id)).length,t('Linked claims','已关联声明')],[rows.length,t('Theorems','定理')],[p.supplemental_results.length,t('Supplemental','补充结果')]]));
    root.append(h(t('Coverage','四维评分'),'coverage'),coverageCards(p.coverage_claims,rows,transfer));
    const keys=new Set();
    const statuses=findingStatuses();
    function resultSection(title,anchor,items,cls) {
      root.append(h(title,anchor));
      if (!items.length) root.append(empty(t('No '+title.toLowerCase()+'.','暂无'+title+'。')));
      for (const item of items) {
        keys.add(item.id);
        const card=node('article',null,'mr-item');
        card.id=item.id;
        card.dataset.key=item.id;
        const meta=node('div',null,'mr-meta');
        meta.append(node('span',item.id,'mr-pill '+cls),node('span',item.locator||item.scope||'','mr-muted'));
        for (const issue of findings.get(item.id)||[]) {
          const status=issue.assessment.status;
          const kind=findingKinds[issue.classification]||issue.classification;
          const label=status==='no_defect' ? [issue.id,statuses[status]] : [issue.id,kind,statuses[status]];
          const badge=status==='confirmed'?' err':status==='documented'?' supp':'';
          meta.append(link(label.join(' · '),'#'+issue.id,'mr-pill mr-finding-link'+badge));
        }
        // Mark lost characters explicitly. Guessing a symbol can change a hypothesis.
        const raw=item.statement||'';
        const text=raw.replace(/[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f]/g,'\ufffd');
        card.append(meta,node('p',text,'mr-result-text'));
        if (text.includes('\ufffd')) {
          const note=node('p',t('Some characters are unreadable. Check the pinned edition. ',
            '部分字符无法辨认，请核对固定版原文。'),'mr-transcription');
          if (p.source.url) note.append(link(t('Open source','查看原文'),p.source.url));
          card.append(note);
        }
        card.append(node('p',(item.aspects||[]).join(' · '),'mr-muted'));
        if (item.basis) {
          if (typeof item.basis==='string') card.append(node('p',item.basis));
          else {
            if (item.basis.locator) card.append(titled(t('Source location','原文定位'),item.basis.locator));
            if (item.basis.note) card.append(node('p',item.basis.note));
          }
        }
        if (map.has(item.id)) {
          card.append(lines(map.get(item.id).map(binding=>{
            const entry=declarationLink(binding);
            if (!binding.note) return entry;
            const group=document.createDocumentFragment();
            group.append(entry,node('div',binding.note,'mr-binding-note'));
            return group;
          })));
        }
        root.append(card);
      }
    }
    resultSection(t('Claims','原文声明'),'claims',p.claims,'claim');resultSection(t('Supplemental Results','补充结果'),'supplemental',p.supplemental_results,'supp');
    for (const key of transfer?.archived||[]) {
      const archived=node('article',null,'mr-item');
      archived.id=key;
      archived.append(link(t('Historical evidence · ','历史证据 · ')+key,transfer.url),node('p',
        t('The original release linked an external result. This library does not claim that proof.',
          '原版本引用了其他论文的结果。此记录只保留历史归属，不计入本仓证明。')));
      root.append(archived);
    }
    findingsSection(p,keys);
    paperMath(refs);
    objectSection('paper');
    root.append(h(t('Theorems','定理'),'theorems'));
    if (library) {
      const title=node('h3',t('Build a module','按模块编译'));
      title.id='build';
      const targets = [...papers[id].modules, ...(transfer?.retained || [])];
      root.append(title,moduleBuild(targets,rows));
    }
    if (transfer && Object.keys(transfer.providers).length) {
      const refs=node('details',null,'mr-item');
      refs.append(node('summary',t('Proofs supplied by other papers','其他论文提供的证明')),
        lines(Object.values(transfer.providers).map(([key,paper,fqn])=>
          link(paper+' · '+fqn,library.detail(key,paper,fqn)))));
      root.append(refs);
    }
    root.append(theoremList(rows,id),h(t('Relations','关联'),'relations'),relations(p.relations,papers,units,keys));
    sectionLayout({overview:t('Overview','概览'),coverage:t('Coverage','四维评分'),claims:t('Claims','Claims · 原文声明'),supplemental:t('Supplemental results','Supp Results · 补充结果'),errata:t('Findings','论文勘误'),definitions:t('Definitions','定义'),theorems:t('Theorems','定理'),relations:t('Relations','关联')});
  }
  async function unitPage(papers,units,domainLabels) {
    const idx=units[id];if(!idx)throw Error('Unknown Unit '+id);
    const [u,view]=await Promise.all([get('units/'+idx.level+'/'+encodeURIComponent(id)+'.json'),get('reader/units/'+encodeURIComponent(id)+'.json')]);
    if(u.id!==id||view.id!==id)throw Error('Unit identity mismatch');
    const rows=view.theorems, related=Array.from(new Set(rows.flatMap(r=>(r.paper_links||[]).map(x=>x.paper_id)))).sort();
    const path=topicTrail(idx.level,idx.topic||u.topic);
    path.prepend(link(t('Module tree','模块树'),route('units.html')));
    path.append(node('code',id));
    const domains=node('p',u.domains.join(' · '),'mr-muted');
    domainLabels.then(labels=>{
      if (labels) domains.textContent=u.domains.map(id=>labels.get(id)||id).join(' · ');
    });
    root.replaceChildren(path,node('h1',u.title),node('p',u.summary||''),domains);
    root.append(stats([[u.modules.length,t('Modules','模块')],[rows.length,t('Theorems','定理')],[u.domains.length,t('Domains','领域')],[related.length,t('Related papers','关联论文')]]));
    objectSection('unit');
    root.append(h(t('Related papers','关联论文'),'related-papers'),lines(related.filter(k=>papers[k]).map(k=>link(papers[k].title,paperRoute(k)))),h(t('Modules','模块'),'modules'));
    const moduleNames=new Set(rows.map(r=>r.module));
    for (const m of u.modules) {
      const card=node('article',null,'mr-item'), actions=node('div',null,'mr-actions');
      card.id='import-'+m.module;
      actions.append(copyButton(t('Copy import','复制 import'),'import '+m.module),link(t('Lean source','Lean 源码'),source(m.file)));
      if (moduleNames.has(m.module)) actions.append(link(t('Theorems ↓','定理 ↓'),'#module-'+encodeURIComponent(m.module)));
      card.append(node('h3',m.module),node('p',m.file,'mr-muted'),node('p',m.summary||''),actions);
      root.append(card);
    }
    root.append(h(t('Theorems','定理'),'theorems'),theoremList(rows,null),h(t('Relations','关联'),'relations'),relations(u.relations,papers,units,new Set()));
    sectionLayout({overview:t('Overview','概览'),definitions:t('Definitions','定义'),'related-papers':t('Related papers','关联论文'),modules:t('Modules','模块'),theorems:t('Theorems','定理'),relations:t('Relations','关联')});
  }
  try {
    if (root.dataset.paperSources) {
      library = await window.paperLibrary(root, {node,link,route,t,dimensions,gradeBadge,gradeOptions,matchesGrade,fetchPinned});
      if (kind === 'papers') {
        await library.catalog();
        root.dataset.readerReady='true';
        return;
      }
      if (domain) {
        owner = library.library;
        if (owner==='Qatlib' || !library.registry[owner].count) throw Error(t('Unknown domain paper','未知领域论文'));
        base = new URL(library.raw(owner));
      }
    }
    if (!library) {
      keepLanguageLinks();
      window.addEventListener('hashchange',keepLanguageLinks);
    }
    // Domain titles enhance the IDs from the Unit records. Never block the reader on them.
    const labels=kind==='unit'||kind==='units' ? get('domains.json')
      .then(data=>new Map((data.domains||[]).map(d=>[d.id,d.title]))).catch(()=>null) : null;
    const [manifest,papers,units]=await Promise.all([get('manifest.json'),
      kind==='units'?null:get('papers.json'),get('units.json')]);
    const spec = library?.registry[owner];
    if (manifest.schema_version!==4 ||
        !manifest.libraries.some(lib=>lib.namespace===owner && lib.commit===(spec?.code||root.dataset.publicCommit)) ||
        (domain && manifest.libraries.some(lib=>lib.lean_toolchain!==spec.lean ||
          (lib.namespace==='Qatlib' && lib.commit!==spec.qatlib)))) throw Error('Metadata and library mismatch');
    if (!domain && root.dataset.objectCommit && window.qatlibObjects) {
      objects=window.qatlibObjects(root,{node,link,copyButton,source,unitRoute,paperRoute,t,units,fetchPinned});
    }
    if(kind==='paper'||domain)await paperPage(papers,units);
    else if(kind==='unit')await unitPage(papers,units,labels);
    else if(kind==='units') unitsCatalog(units,labels);
    else {const g=await get('reader/catalog.json');catalog(papers,Object.fromEntries(g.papers.map(r=>[r.id,r.grades])));}
    root.dataset.readerReady='true';
    if(location.hash){const target=document.getElementById(fragment());if(target) {
      const module=target.closest('.qt-module');
      if (module) { module.open=true; target.open=true; }
      if (target.id.startsWith('import-')) {
        target.tabIndex=-1;
        target.focus({preventScroll:true});
      }
      target.scrollIntoView({behavior:"instant",block:"start"});
    }}
  } catch(error) {
    const repo=library?.metadata(owner)||'https://github.com/'+root.dataset.metadataRepository;
    const revision=library?.registry[owner]?.revision||root.dataset.coreMetadata;
    root.replaceChildren(node('h1',t('Metadata could not be loaded','无法读取本版元数据')),node('p',error.message),
      link(t('Open pinned Metadata','查看固定版本的元数据'),revision?repo+'/tree/'+revision+'/metadata':new URL('manifest.json',base)),
      node('p',t('Reload to retry this release.','请刷新页面重试本版数据。')));
    console.error(error);
  }
})();
