// Optional compiled-object companion. Keep the v4 reader usable if this resource is unavailable.
window.qatlibObjects = function(root, {node, link, copyButton, source, unitRoute, paperRoute, t, units,
                                     fetchPinned=(url,timeout)=>fetch(url,{signal:AbortSignal.timeout(timeout)})}) {
  const {objectCommit, objectDigest, publicCommit, coreMetadata} = root.dataset;
  if (!/^[a-f0-9]{40}$/.test(objectCommit || '') || !/^[a-f0-9]{64}$/.test(objectDigest || '')) return null;
  const base = 'https://raw.githubusercontent.com/quantum-atlas-ai/qatlib-metadata/'+objectCommit+'/object-index/';
  const cache = new Map();
  const unavailable = t('Definition lookup is unavailable for this release. The theorem reader remains available.',
                        '本版定义检索暂不可用，仍可查阅定理。');
  const definitions = new Set(['def','abbrev','structure','inductive','class','opaque']);
  let owner, local = new Map();
  const read = (file, sha) => {
    if (!cache.has(file)) cache.set(file, (async () => {
      const res = await fetchPinned(base+file,30000);
      if (!res.ok) throw Error('HTTP '+res.status);
      let data = new Uint8Array(await res.arrayBuffer());
      if (data[0] === 31 && data[1] === 139) {
        const stream = new Blob([data]).stream().pipeThrough(new DecompressionStream('gzip'));
        data = new Uint8Array(await new Response(stream).arrayBuffer());
      }
      const hash = await crypto.subtle.digest('SHA-256',data);
      const actual = [...new Uint8Array(hash)].map(x=>x.toString(16).padStart(2,'0')).join('');
      if (actual !== sha) throw Error('Object digest mismatch');
      return JSON.parse(new TextDecoder().decode(data));
    })().catch(e=>{cache.delete(file);throw e;}));
    return cache.get(file);
  };
  async function index() {
    const d = await read('index.json',objectDigest);
    if (d.format !== 'qatlib.objects.v1' || d.namespace !== 'Qatlib' ||
        d.code !== publicCommit || d.metadata !== coreMetadata) throw Error('Object revision mismatch');
    return d;
  }
  function address(key, name, kind, module, line) {
    const [scope,id] = key.split('/');
    if (key === owner && document.getElementById(name)) return '#'+encodeURIComponent(name);
    const anchor = '#'+encodeURIComponent(name);
    if (scope === 'unit' && Object.hasOwn(units,id)) return unitRoute(units[id].level,id)+anchor;
    if (scope === 'paper') return paperRoute(id,name);
    return source(module.replaceAll('.','/')+'.lean')+'#L'+line;
  }
  function ref(n) {
    const row = local.get(n);
    if (row) return link(n.split('.').at(-1),address(owner,n,row.kind,row.module,row.line),'qo-ref');
    const b = node('button',n,'qo-ref');
    b.type='button';
    b.onclick=async()=>{
      b.disabled=true;
      try {
        const routes=await read('routes.json.gz',(await index()).routes_sha256);
        if (!Object.hasOwn(routes,n)) throw Error('Unknown object');
        const [key,kind,module,line]=routes[n];
        location.assign(address(key,n,kind,module,line));
      } catch {b.disabled=false;b.title=unavailable;b.textContent=t('Retry','重试')+' · '+n;}
    };
    return b;
  }
  function group(title, refs) {
    const panel=node('details',null,'qo-links');
    panel.append(node('summary',title+' · '+refs.length));
    let offset=0;
    function more() {
      panel.querySelector('.qo-more')?.remove();
      for(const n of refs.slice(offset,offset+30))panel.append(ref(n));
      offset+=30;
      if(offset<refs.length) {
        const b=node('button',t('More','查看更多'),'qo-more');
        b.type='button';b.onclick=more;panel.append(b);
      }
    }
    panel.addEventListener('toggle',()=>{if(panel.open&&!offset)more();});
    return panel;
  }
  function references(row, target) {
    if(!row || target.querySelector('.qo-edges'))return;
    const area=node('div',null,'qo-edges');
    const sets=[
      [t('In the type','类型或陈述中引用'),row.type_refs],
      [t('In the definition','定义体中引用'),row.value_refs],
      [t('In the proof','证明体中引用'),row.proof_refs],
      [t('Used in types and statements','引用它的类型和陈述'),row.used_by.type_refs],
      [t('Used in definitions','引用它的定义'),row.used_by.value_refs],
      [t('Used in proofs','引用它的证明'),row.used_by.proof_refs]
    ];
    for(const [title, items] of sets)if(items?.length)area.append(group(title,items));
    if(area.childNodes.length)target.append(area);
  }
  function detail(row) {
    const panel=node('details',null,'qo-card');
    panel.id=row.fqn;
    const label=node('summary');
    const name=node('code',row.fqn.split('.').at(-1));
    name.title=row.fqn;
    label.append(node('span',row.kind,'qo-kind'),name);
    if(row.note)label.append(node('span',row.note,'qo-note'));
    panel.append(label);
    panel.addEventListener('toggle',()=>{
      if(!panel.open || panel.children.length>1)return;
      const actions=node('div',null,'mr-actions');
      const file=row.module.replaceAll('.','/')+'.lean';
      actions.append(copyButton(t('Copy import','复制 import'),'import '+row.module),
        copyButton(t('Copy full name','复制全名'),row.fqn),
        link(t('Lean source','Lean 源码'),source(file)+'#L'+row.line+'-L'+row.last));
      panel.append(node('code',row.fqn,'qo-full'),node('pre',row.type,'mr-statement'),
        node('code','import '+row.module,'qo-full'),actions);
      if(row.kind!=='opaque') {
        const show=node('button',t('Show definition','查看定义'));
        const raw=node('pre',null,'mr-statement qo-source');raw.hidden=true;
        show.type='button';show.setAttribute('aria-expanded','false');
        show.onclick=async()=>{
          if(!raw.hidden){
            raw.hidden=true;show.setAttribute('aria-expanded','false');
            show.textContent=t('Show definition','查看定义');return;
          }
          show.disabled=true;
          try{
            if(!raw.textContent) {
              const url='https://raw.githubusercontent.com/quantum-atlas-ai/qatlib/'+publicCommit+'/'+file.split('/').map(encodeURIComponent).join('/');
              if(!cache.has(url))cache.set(url,fetchPinned(url,20000).then(r=>{
                if(!r.ok)throw Error('Source unavailable');return r.text();
              }).catch(e=>{cache.delete(url);throw e;}));
              const lines=(await cache.get(url)).split(/\r?\n/);
              if(row.line<1 || row.last>lines.length || row.last<row.line)throw Error('Source location mismatch');
              raw.textContent=lines.slice(row.line-1,row.last).join('\n');
            }
            raw.hidden=false;show.setAttribute('aria-expanded','true');
            show.textContent=t('Hide definition','收起定义');
          }catch{show.textContent=t('Retry source','重试读取源码');}
          finally{show.disabled=false;}
        };
        actions.prepend(show);panel.append(raw);
      }
      if(row.fields.length)panel.append(node('p',t('Fields · ','字段 · ')+row.fields.join(' · ')));
      if(row.constructors.length)panel.append(node('p',t('Constructors · ','构造器 · ')+row.constructors.join(' · ')));
      references(row,panel);
    });
    return panel;
  }
  function lookup() {
    const pane=node('section',null,'qo-search');
    const title=node('strong',t('Look up a definition','查找定义'));
    const input=node('input'), go=node('button',t('Search','查找'));
    input.type='search';input.placeholder=t('Name or module, e.g. phaseS','名称或模块，如 phaseS');
    input.setAttribute('aria-label',title.textContent);
    const form=node('form'), out=node('div',null,'qo-global');
    form.append(input,go);out.setAttribute('aria-live','polite');pane.append(title,form,out);
    form.onsubmit=async e=>{
      e.preventDefault();
      const q=input.value.trim().toLowerCase();
      if(!q){out.replaceChildren();return;}
      go.disabled=true;
      out.replaceChildren(node('span',t('Checking this release…','正在核对本版定义…')));
      try {
        const names=await read('names.json.gz',(await index()).names_sha256);
        const score=n=>n.toLowerCase()===q?0:n.split('.').at(-1).toLowerCase()===q?1:
          n.split('.').at(-1).toLowerCase().startsWith(q)?2:3;
        const hits=names.filter(([n,k,,m])=>k!=='instance' && (n+' '+m).toLowerCase().includes(q))
          .sort((a,b)=>score(a[0])-score(b[0]) || a[0].length-b[0].length);
        out.replaceChildren(node('small',hits.length+t(' matches · showing up to 20',' 个匹配项 · 最多显示 20 个')));
        for(const [n,k,o,m,l] of hits.slice(0,20)) {
          const a=link(n,address(o,n,k,m,l),'qo-result');a.prepend(node('span',k,'qo-kind'));out.append(a);
        }
      }catch{out.textContent=unavailable;}finally{go.disabled=false;}
    };
    return pane;
  }
  function mount(key, container, count) {
    owner=key;
    container.textContent=t('Loading definitions…','正在加载定义…');
    const load=async()=>{
      try{
        const desc=(await index()).owners[key];
        if(!desc){
          count.textContent='0';
          container.textContent=t('No public definitions indexed for this entry.','本条目没有已索引的公开定义。');
          container.dataset.objectsReady='true';return;
        }
        const page=await read(key+'.json.gz',desc.sha256);
        if(page.code!==publicCommit || page.metadata!==coreMetadata || page.owner!==key ||
            page.declarations.length!==desc.declarations)throw Error('Unexpected scope');
        local=new Map(page.declarations.map(r=>[r.fqn,r]));
        const rows=page.declarations.filter(r=>definitions.has(r.kind));
        if(rows.length!==desc.definitions)throw Error('Object count mismatch');
        const instances=page.declarations.filter(r=>r.kind==='instance' && r.proof_refs===null);
        count.textContent=String(rows.length);
        const filters=node('div',null,'qo-filter'),input=node('input'),select=node('select');
        const status=node('small',null,'mr-muted'), list=node('div',null,'qo-list');
        input.type='search';
        input.placeholder=t('Filter by name, type, module or note','按名称、类型、模块或说明筛选');
        input.setAttribute('aria-label',input.placeholder);
        select.setAttribute('aria-label',t('Declaration kind','声明种类'));
        const entries=[...rows,...instances];
        const cards=new Map();
        for(const k of ['',...new Set(entries.map(r=>r.kind))]){
          const opt=node('option',k||t('All definitions','全部定义'));opt.value=k;select.append(opt);
        }
        filters.append(input,select);
        let shown=30;
        function filter(){
          const words=input.value.trim().toLowerCase().split(/\s+/);
          const hits=entries.filter(r=>(select.value?r.kind===select.value:r.kind!=='instance') &&
            words.every(w=>[r.fqn,r.note,r.type,r.module].join(' ').toLowerCase().includes(w)));
          list.replaceChildren();
          for(const row of hits.slice(0,shown)){
            if(!cards.has(row.fqn))cards.set(row.fqn,detail(row));
            list.append(cards.get(row.fqn));
          }
          status.textContent=Math.min(hits.length,shown)+' / '+hits.length+t(' · direct references within this release',' · 仅显示本版内的直接引用');
          if(shown<hits.length){
            const more=node('button',t('Show more','加载更多'),'qo-more');
            more.onclick=()=>{shown+=30;filter();};list.append(more);
          }
        }
        function reveal(){
          let name;
          try{name=decodeURIComponent(location.hash.slice(1));}catch{return;}
          const row=local.get(name);
          if(!row || row.kind==='theorem'||row.proof_refs!==null)return;
          if(!document.getElementById(name)){
            input.value=name;select.value=row.kind;shown=entries.length;filter();
          }
          const panel=cards.get(name);
          if(panel){panel.open=true;panel.scrollIntoView({block:'start'});}
        }
        input.oninput=select.onchange=()=>{shown=30;filter();};
        window.addEventListener('hashchange',reveal);
        container.replaceChildren();
        if(entries.length)container.append(filters,status,list);
        else container.append(node('p',t('No named definitions in this entry.','本条目没有具名定义。')));
        filter();reveal();
        for(const open of root.querySelectorAll('details.mr-theorem[open]')){
          references(local.get(open.id),open.querySelector('[data-theorem-detail]'));
        }
        container.dataset.objectsReady='true';
      }catch{
        const button=node('button',t('Retry','重试'));button.onclick=load;
        container.replaceChildren(node('p',unavailable),button);
      }
    };
    load();
  }
  return {lookup,mount,theorem:(name,target)=>references(local.get(name),target)};
};
