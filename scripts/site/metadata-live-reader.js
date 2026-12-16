// Read immutable, owner-scoped Metadata directly from the public repository.
// All data is inserted as text, not HTML. The page itself contains no research records.
(async () => {
  const root = document.querySelector('[data-live-reader]');
  if (!root) return;
  let base = new URL(root.dataset.metadataBase, document.baseURI);
  const locale = new URL(root.dataset.localeRoot, document.baseURI);
  const sourceBase = root.dataset.sourceBase;
  const domain = root.dataset.liveReader === 'domain-paper';
  let library, owner = 'Qatlib';
  const kind = root.dataset.liveReader, id = domain ? new URLSearchParams(location.search).get('id') : root.dataset.readerId;
  const zh = document.documentElement.lang.toLowerCase().startsWith('zh');
  const t = (en,cn) => zh ? cn : en;
  const cache = new Map();
  function get(path) {
    if (!cache.has(path)) cache.set(path, fetch(new URL(path, base)).then(r => {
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
  const paperRoute = (paper, anchor='') => domain ? library.detail(owner,paper,anchor) : route('papers/'+encodeURIComponent(paper)+'/'+(anchor?'#'+encodeURIComponent(anchor):''));
  const unitRoute = (level, owner) => route('units/'+encodeURIComponent(level)+'/'+encodeURIComponent(owner)+'/');
  const h = (text, anchor) => {const el=node('h2',text);if(anchor)el.id=anchor;return el;};
  const lines = (rows) => {const ul=node('ul');for(const row of rows){const li=node('li');li.append(row);ul.append(li);}return ul;};
  const empty = text => node('p',text,'mr-empty');
  const copyButton = (label,value) => {
    const b=node('button',label);b.type='button';b.dataset.copy=value;
    b.addEventListener('click',async()=>{try{await navigator.clipboard.writeText(value);b.textContent='Copied';setTimeout(()=>b.textContent=label,1200);}catch{b.textContent='Copy failed';}});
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

    function active(key) {
      for(const tab of tabs) {
        if(tab.dataset.sectionTarget===key)tab.setAttribute('aria-current','location');
        else tab.removeAttribute('aria-current');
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
        const hash=decodeURIComponent(location.hash.slice(1));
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
  function coverageCards(coverage,theorems) {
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
        if(example) {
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
  function theoremCard(row, owner) {
    const details=node('details',null,'mr-item mr-theorem');
    details.id=row.fqn;details.dataset.theoremFqn=row.fqn;
    const summary=node('summary');summary.append(node('span',row.fqn,'mr-theorem-name'));
    const note=row.note||row.statement, noteType=row.note_source||'formal_statement';
    const label=noteType==='curated_note'?'Note · curated description':noteType==='formal_statement'?'Note · formal statement':'Note';
    const n=node('span',null,'mr-theorem-note');n.dataset.theoremNoteSource=noteType;
    n.append(node('strong',label+': '),document.createTextNode(note.length>280?note.slice(0,280).trimEnd()+'…':note));
    summary.append(n);
    const refs=node('span',null,'mr-theorem-relations');refs.append(node('strong','Related: '));
    for(const rel of row.paper_links||[]) {
      const keys=[...(rel.claims||[]).map(k=>[k,'Claim','claim']),...(rel.supplemental?[[rel.supplemental,'Supplemental Result','supp']]:[])];
      for(const [key,label,cls] of keys) {
        const a=link((rel.paper_id===owner?'':rel.paper_id+' · ')+label+' '+key,rel.paper_id===owner?'#'+key:paperRoute(rel.paper_id,key),'mr-pill '+cls);
        a.dataset.theoremRelation=cls;refs.append(a);
      }
    }
    if(refs.children.length===1)refs.append(node('span','No linked Paper Claim or Supplemental Result','mr-muted'));
    summary.append(refs);details.append(summary);
    const target=node('div');target.dataset.theoremDetail='';details.append(target);
    details.addEventListener('toggle',()=>{
      if(!details.open||target.childNodes.length)return;
      target.append(node('p',row.module+' · '+row.file,'mr-muted'));
      const actions=node('div',null,'mr-actions');actions.append(copyButton('Copy import','import '+row.module),copyButton('Copy #check','#check '+row.fqn),copyButton('Copy statement',row.statement),link('Lean source',source(row.file)));
      target.append(actions);
      if(note.length>280){const full=node('div',null,'mr-theorem-note');full.append(node('strong','Full Note: '),document.createTextNode(note));target.append(full);}
      const pre=node('pre',null,'mr-statement');pre.append(node('code',row.statement));target.append(pre);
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
      else if(t.includes(':')&&papers[t.split(':')[0]])a=link(t,paperRoute(...t.split(':',2)));
      else a=node('span',t);
      const d=node('span');d.append(a,document.createTextNode(' · '+r.kind+(r.note?' · '+r.note:''))); return d;
    }));
  }
  function theoremList(rows,owner) {
    const d=node('div');if(!rows.length){d.append(empty('No indexed theorems.'));return d;}
    const search=node('input');search.type='search';search.placeholder='Filter theorems by name or Note';search.setAttribute('aria-label','Filter theorems');
    const result=node('p',rows.length+' theorems','mr-muted');const content=node('div');
    const cards=rows.map(row=>theoremCard(row,owner));content.append(...cards);
    search.addEventListener('input',()=>{const q=search.value.trim().toLowerCase();let n=0;for(let i=0;i<rows.length;i++){cards[i].hidden=!(rows[i].fqn+' '+rows[i].note).toLowerCase().includes(q);if(!cards[i].hidden)n++;}result.textContent=n+' / '+rows.length;});
    d.append(search,result,content);return d;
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
  function catalog(papers,units,domainData,grades) {
    const isPaper=kind==='papers', rows=isPaper?papers:units;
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
    let matches;
    if(isPaper) {
      const dimension=input('dimension',t('Coverage dimension','覆盖维度'),[['',t('Any dimension','任一维度')],...dimensions]);
      const grade=input('grade',t('Coverage grade','覆盖等级'),gradeOptions());
      matches=key=>matchesGrade(grades[key],dimension.value,grade.value);
    } else {
      const level=input('level',t('Level','层级'),[['',t('All levels','全部层级')],['Concepts','Concepts'],['Foundations','Foundations']]);
      const domain=input('domain',t('Domain','领域'),[['',t('All domains','全部领域')],...(domainData.domains||[]).map(d=>[d.id,d.title])]);
      if(['Concepts','Foundations'].includes(query.get('level')))level.value=query.get('level');
      matches=key=>(!level.value||rows[key].level===level.value)&&(!domain.value||rows[key].domains.includes(domain.value));
    }
    const all=Object.entries(rows).sort(([a],[b])=>a.localeCompare(b)).map(([key,row])=>{
      const a=link('',isPaper?paperRoute(key):unitRoute(row.level,key));a.dataset.readerItem='';
      const info=isPaper
        ? [row.year,row.claims+t(' claims',' 条原文声明'),row.theorems+t(' theorems',' 条定理'),row.supplemental_results+t(' supplemental',' 项补充结果')]
        : [row.level,row.domains.length+t(' domains',' 个领域')];
      const summary=node('p',null,'mr-muted mr-catalog-summary');
      for(const part of info)summary.append(node('span',part));
      a.append(node('span',key,'mr-pill'),node('h3',row.title),summary);
      const terms=[key,row.title,...(row.authors||[]),row.year];
      if(isPaper) {
        a.append(catalogCoverage(grades[key]));
        terms.push(...dimensions.map(([dim])=>gradeLabel(grades[key][dim])));
      }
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
    root.replaceChildren(node('h1',isPaper?t('Papers','论文'):t('Units','单元')),filters,status,cards);apply();
  }
  function moduleBuild(modules) {
    const selector=node('select');
    selector.setAttribute('aria-label',t('Lean module','选择 Lean 模块'));
    const area=node('div',null,'pl-commands');
    const content=node('div',null,'pl-commands');
    for (const m of new Set(modules)) {
      if (/^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(m) &&
          ['Qatlib', owner].includes(m.split('.')[0])) selector.add(new Option(m,m));
    }
    if (!selector.length) return empty(t('No indexed build target.','暂无已索引的构建目标。'));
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

  function findingsSection(p, keys) {
    const statuses=library?.statuses || {confirmed:'Confirmed',documented:'Documented',no_defect:'No defect'};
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
      const classification={
        counterexample:t('Counterexample','反例'),boundary:t('Boundary','适用边界'),
        typo:t('Typo','笔误'),superseded:t('Superseded','已被更新')
      };
      const head=node('div',null,'mr-meta');
      head.append(link(e.id,'#'+e.id),node('span',classification[e.classification]||e.classification),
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
    root.replaceChildren(breadcrumb,node('h1',p.title),node('p',p.authors.join(', ')+' · '+p.year+(p.venue?' · '+p.venue:'')),node('p',p.summary||''));
    const refs=node('div',null,'mr-links');
    if(p.doi)refs.append(link('DOI','https://doi.org/'+p.doi));
    if(p.arxiv_id)refs.append(link('arXiv','https://arxiv.org/abs/'+p.arxiv_id));
    if(p.source.url)refs.append(link('Pinned source',p.source.url));
    for(const s of p.source.supplements||[])refs.append(link(s.title||'Supplement',s.url));
    root.append(refs,node('p',[p.source.kind,p.source.version,p.source.edition,p.source.commit,p.source.sha256].filter(Boolean).join(' · '),'mr-muted mr-source'));
    const map=new Map();for(const b of p.theorem_bindings){for(const k of [...b.claims,...(b.supplemental?[b.supplemental]:[])]){if(!map.has(k))map.set(k,[]);map.get(k).push({fqn:b.fqn});}}
    root.append(stats([[p.claims.length,t('Claims','原文声明')],[p.claims.filter(c=>map.has(c.id)).length,t('Linked claims','已关联声明')],[rows.length,t('Theorems','定理')],[p.supplemental_results.length,t('Supplemental','补充结果')]]));
    root.append(h(t('Coverage','四维评分'),'coverage'),coverageCards(p.coverage_claims,rows));
    const keys=new Set();
    function resultSection(title,anchor,items,cls) {root.append(h(title,anchor));if(!items.length)root.append(empty('No '+title.toLowerCase()+'.'));for(const item of items){keys.add(item.id);const card=node('article',null,'mr-item');card.id=item.id;card.dataset.key=item.id;const meta=node('div',null,'mr-meta');meta.append(node('span',item.id,'mr-pill '+cls),node('span',item.locator||item.scope||'','mr-muted'));card.append(meta,node('p',item.statement),node('p',(item.aspects||[]).join(' · '),'mr-muted'));if(item.basis)card.append(node('p',typeof item.basis==='string'?item.basis:JSON.stringify(item.basis)));if(map.has(item.id))card.append(anchors(map.get(item.id)));root.append(card);}}
    resultSection('Claims','claims',p.claims,'claim');resultSection('Supplemental Results','supplemental',p.supplemental_results,'supp');
    findingsSection(p,keys);
    root.append(h(t('Theorems','定理'),'theorems'));
    if (library) {
      const title=node('h3',t('Build a module','按模块编译'));
      title.id='build';
      root.append(title,moduleBuild(papers[id].modules));
    }
    root.append(theoremList(rows,id),h(t('Relations','关联'),'relations'),relations(p.relations,papers,units,keys));
    sectionLayout({overview:t('Overview','概览'),coverage:t('Coverage','四维评分'),claims:t('Claims','Claims · 原文声明'),supplemental:t('Supplemental results','Supp Results · 补充结果'),errata:t('Findings','论文勘误'),theorems:t('Theorems','定理'),relations:t('Relations','关联')});
  }
  async function unitPage(papers,units,domainData) {
    const idx=units[id];if(!idx)throw Error('Unknown Unit '+id);
    const [u,view]=await Promise.all([get('units/'+idx.level+'/'+encodeURIComponent(id)+'.json'),get('reader/units/'+encodeURIComponent(id)+'.json')]);
    if(u.id!==id||view.id!==id)throw Error('Unit identity mismatch');
    const rows=view.theorems, related=Array.from(new Set(rows.flatMap(r=>(r.paper_links||[]).map(x=>x.paper_id)))).sort();
    root.replaceChildren(link('Units',route('units.html')),node('h1',u.title),node('p',u.summary||''),node('p',u.domains.map(d=>(domainData.domains||[]).find(x=>x.id===d)?.title||d).join(' · '),'mr-muted'));
    root.append(stats([[u.modules.length,'Modules'],[rows.length,'Theorems'],[u.domains.length,'Domains'],[related.length,'Related papers']]),h('Related papers','related-papers'),lines(related.filter(k=>papers[k]).map(k=>link(papers[k].title,paperRoute(k)))),h('Modules','modules'));
    for(const m of u.modules){const card=node('article',null,'mr-item');card.append(node('h3',m.module),node('p',m.file,'mr-muted'),node('p',m.summary||''),copyButton('Copy import','import '+m.module),link('Lean source',source(m.file)));root.append(card);}
    root.append(h('Theorems','theorems'),theoremList(rows,null),h('Relations','relations'),relations(u.relations,papers,units,new Set()));
    sectionLayout({overview:t('Overview','概览'),'related-papers':t('Related papers','关联论文'),modules:t('Modules','模块'),theorems:t('Theorems','定理'),relations:t('Relations','关联')});
  }
  try {
    if (root.dataset.paperSources) {
      library = await window.paperLibrary(root, {node,link,route,t,dimensions,gradeBadge,gradeOptions,matchesGrade});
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
    const [manifest,papers,units,domainData]=await Promise.all([get('manifest.json'),get('papers.json'),get('units.json'),kind==='unit'||kind==='units'?get('domains.json'):null]);
    const spec = library?.registry[owner];
    if (manifest.schema_version!==4 ||
        !manifest.libraries.some(lib=>lib.namespace===owner && lib.commit===(spec?.code||root.dataset.publicCommit)) ||
        (domain && manifest.libraries.some(lib=>lib.lean_toolchain!==spec.lean ||
          (lib.namespace==='Qatlib' && lib.commit!==spec.qatlib)))) throw Error('Metadata and library mismatch');
    if(kind==='paper'||domain)await paperPage(papers,units);
    else if(kind==='unit')await unitPage(papers,units,domainData);
    else {const g=await get('reader/catalog.json');catalog(papers,units,domainData,Object.fromEntries(g.papers.map(r=>[r.id,r.grades])));}
    root.dataset.readerReady='true';
    if(location.hash){const target=document.getElementById(decodeURIComponent(location.hash.slice(1)));if(target)target.scrollIntoView({behavior:"instant",block:"start"});}
  } catch(error) {
    root.replaceChildren(node('h1','Metadata could not be loaded'),node('p',error.message),link('Open pinned Metadata',base.href),node('p','Reload to retry. No data from another release is substituted.'));
    console.error(error);
  }
})();
