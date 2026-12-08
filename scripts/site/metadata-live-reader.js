// Read immutable, owner-scoped Metadata directly from the public repository.
// All data is inserted as text, not HTML. The page itself contains no research records.
(async () => {
  const root = document.querySelector('[data-live-reader]');
  if (!root) return;
  const base = new URL(root.dataset.metadataBase, document.baseURI);
  const locale = new URL(root.dataset.localeRoot, document.baseURI);
  const sourceBase = root.dataset.sourceBase;
  const kind = root.dataset.liveReader, id = root.dataset.readerId;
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
  const source = (file) => sourceBase + file.split('/').map(encodeURIComponent).join('/');
  const paperRoute = (owner, anchor='') => route('papers/'+encodeURIComponent(owner)+'/'+(anchor?'#'+encodeURIComponent(anchor):''));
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
  const anchors = (rows) => lines(rows.map(r=>link(r.fqn,'#'+encodeURIComponent(r.fqn),'mr-fqn-link')));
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
  function coverageCards(coverage) {
    const grades=node('div',null,'mr-grades');
    const dims=[['math',t('Mathematical content','数学内容')],['asymptotic',t('Asymptotic bounds','渐近复杂度')],['circuit',t('Circuit realization','电路实现')],['resource',t('Resource estimates','资源开销')]];
    for(const [dim,title] of dims) {
      const g=coverage[dim],card=node('article',null,'mr-card');
      card.dataset.dimension=dim;
      const head=node('div',null,'mr-grade-header');
      const rank=node('span',g.rank==='not_applicable'?'N/A':g.rank,'mr-grade');
      rank.dataset.grade=rank.textContent;
      rank.setAttribute('aria-label',t('Grade ','评级 ')+rank.textContent);
      head.append(node('h3',title),rank);card.append(head);
      if(g.rank==='not_applicable'){card.append(node('p',g.reason));}
      else {
        card.append(titled(t('Target','目标'),g.target),titled(t('Boundary','边界'),g.boundary));
        const evidence=node('details',null,'mr-grade-evidence');
        const rows=g.covered_by||[];
        evidence.append(node('summary',t('Linked evidence','关联证据')+' ('+rows.length+')'));
        evidence.append(rows.length?anchors(rows):empty(t('No linked evidence.','无关联证据。')));
        card.append(evidence);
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
      else if(units[t])a=link(t,unitRoute(units[t].level,t));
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
  function catalog(papers,units,domainData,grades) {
    const isPaper=kind==='papers', rows=isPaper?papers:units;
    const filters=node('div',null,'mr-filter'), cards=node('div',null,'mr-catalog'), status=node('p',null,'mr-muted');
    function input(label,options) {const holder=node('label',label);const c=node(options?'select':'input');if(options)for(const [v,t] of options){const o=node('option',t);o.value=v;c.append(o);}else c.type='search';holder.append(c);filters.append(holder);return c;}
    const search=input('Search'), level=input('Level', [['','All'],['Concepts','Concepts'],['Foundations','Foundations']]);
    const grade=input('Grade',[['','All grades'],...Array.from(new Set(Object.values(grades).flatMap(Object.values))).sort().map(v=>[v,v])]);
    const domain=input('Domain',[['','All domains'],...(domainData.domains||[]).map(d=>[d.id,d.title])]);
    level.parentElement.hidden=isPaper;grade.parentElement.hidden=!isPaper;domain.parentElement.hidden=isPaper;
    const all=Object.entries(rows).sort(([a],[b])=>a.localeCompare(b)).map(([key,row])=>{
      const a=link('',isPaper?paperRoute(key):unitRoute(row.level,key));a.dataset.readerItem='';
      a.append(node('span',key,'mr-pill'),node('h3',row.title),node('p',isPaper?row.year+' · '+row.claims+' claims · '+row.theorems+' theorems · '+row.supplemental_results+' supplemental':row.level+' · '+row.domains.length+' domains','mr-muted'));
      if(isPaper)a.append(node('p',Object.values(grades[key]||{}).join(' · ')));
      cards.append(a);return {a,row,key};
    });
    const query=new URL(location.href).searchParams;
    search.value=query.get('q')||'';
    if(!isPaper&&['Concepts','Foundations'].includes(query.get('level')))level.value=query.get('level');
    const apply=()=>{let n=0;const q=search.value.toLowerCase();for(const {a,row,key} of all){const g=Object.values(grades[key]||{});a.hidden=!(key+' '+row.title+' '+(row.authors||[]).join(' ')+' '+(row.year||'')+' '+g.join(' ')).toLowerCase().includes(q)||(!isPaper&&level.value&&row.level!==level.value)||(!isPaper&&domain.value&&!row.domains.includes(domain.value))||(isPaper&&grade.value&&!g.includes(grade.value));if(!a.hidden)n++;}status.textContent=n+' / '+all.length;};
    for(const c of [search,level,grade,domain])c.addEventListener(c===search?'input':'change',apply);
    root.replaceChildren(node('h1',isPaper?'Papers':'Units'),filters,status,cards);apply();
  }
  async function paperPage(papers,units) {
    const [p,view]=await Promise.all([get('papers/'+encodeURIComponent(id)+'.json'),get('reader/papers/'+encodeURIComponent(id)+'.json')]);
    if(p.id!==id||view.id!==id)throw Error('Paper identity mismatch');
    const rows=view.theorems;
    root.replaceChildren(link('Papers',route('papers.html')),node('h1',p.title),node('p',p.authors.join(', ')+' · '+p.year+(p.venue?' · '+p.venue:'')),node('p',p.summary||''));
    const refs=node('div',null,'mr-links');
    if(p.doi)refs.append(link('DOI','https://doi.org/'+p.doi));
    if(p.arxiv_id)refs.append(link('arXiv','https://arxiv.org/abs/'+p.arxiv_id));
    if(p.source.url)refs.append(link('Pinned source',p.source.url));
    for(const s of p.source.supplements||[])refs.append(link(s.title||'Supplement',s.url));
    root.append(refs,node('p',[p.source.kind,p.source.version,p.source.edition,p.source.commit,p.source.sha256].filter(Boolean).join(' · '),'mr-muted mr-source'));
    const map=new Map();for(const b of p.theorem_bindings){for(const k of [...b.claims,...(b.supplemental?[b.supplemental]:[])]){if(!map.has(k))map.set(k,[]);map.get(k).push({fqn:b.fqn});}}
    root.append(stats([[p.claims.length,'Claims'],[p.claims.filter(c=>map.has(c.id)).length,'Linked claims'],[rows.length,'Theorems'],[p.supplemental_results.length,'Supplemental']]));
    root.append(h(t('Coverage','四维评分'),'coverage'),coverageCards(p.coverage_claims));
    const keys=new Set();
    function resultSection(title,anchor,items,cls) {root.append(h(title,anchor));if(!items.length)root.append(empty('No '+title.toLowerCase()+'.'));for(const item of items){keys.add(item.id);const card=node('article',null,'mr-item');card.id=item.id;card.dataset.key=item.id;const meta=node('div',null,'mr-meta');meta.append(node('span',item.id,'mr-pill '+cls),node('span',item.locator||item.scope||'','mr-muted'));card.append(meta,node('p',item.statement),node('p',(item.aspects||[]).join(' · '),'mr-muted'));if(item.basis)card.append(node('p',typeof item.basis==='string'?item.basis:JSON.stringify(item.basis)));if(map.has(item.id))card.append(anchors(map.get(item.id)));root.append(card);}}
    resultSection('Claims','claims',p.claims,'claim');resultSection('Supplemental Results','supplemental',p.supplemental_results,'supp');
    root.append(h('Errata','errata'));if(!p.errata.length)root.append(empty('No errata.'));
    for(const e of p.errata){keys.add(e.id);const card=node('article',null,'mr-item');card.id=e.id;card.append(node('span',e.id+' · '+e.classification,'mr-pill err'),node('p',e.summary),node('p',[e.source.locator,e.assessment.status,e.assessment.basis].filter(Boolean).join(' · '),'mr-muted'));for(const k of e.claims||[])card.append(link(k,'#'+k));for(const url of e.source.evidence_urls||[])card.append(link(url,url));card.append(anchors(e.lean_evidence||[]));root.append(card);}
    root.append(h('Theorems','theorems'),theoremList(rows,id),h('Relations','relations'),relations(p.relations,papers,units,keys));
    sectionLayout({overview:t('Overview','概览'),coverage:t('Coverage','四维评分'),claims:t('Claims','Claims · 原文声明'),supplemental:t('Supplemental results','Supp Results · 补充结果'),errata:t('Errata','勘误'),theorems:t('Theorems','定理'),relations:t('Relations','关联')});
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
    const [manifest,papers,units,domainData]=await Promise.all([get('manifest.json'),get('papers.json'),get('units.json'),get('domains.json')]);
    if(manifest.schema_version!==4||!manifest.libraries.some(lib=>lib.namespace==='Qatlib'&&lib.commit===root.dataset.publicCommit))throw Error('Metadata and Qatlib release mismatch');
    if(kind==='paper')await paperPage(papers,units);
    else if(kind==='unit')await unitPage(papers,units,domainData);
    else {const g=await get('reader/catalog.json');catalog(papers,units,domainData,Object.fromEntries(g.papers.map(r=>[r.id,r.grades])));}
    root.dataset.readerReady='true';
    if(location.hash){const target=document.getElementById(decodeURIComponent(location.hash.slice(1)));if(target)target.scrollIntoView();}
  } catch(error) {
    root.replaceChildren(node('h1','Metadata could not be loaded'),node('p',error.message),link('Open pinned Metadata',base.href),node('p','Reload to retry. No data from another release is substituted.'));
    console.error(error);
  }
})();
