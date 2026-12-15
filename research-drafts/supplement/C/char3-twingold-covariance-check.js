'use strict';
const assert = require('node:assert/strict');
const fdata = [[3,[0,1]],[9,[1,0,1]],[27,[1,2,0,1]],[81,[2,1,0,0,1]]];
for (const [q, p] of fdata) {
  const m=p.length-1, A=Array.from({length:q},(_,x)=>Array.from({length:m},(_,i)=>Math.floor(x/3**i)%3));
  const code=x=>x.reduce((s,t,i)=>s+((t%3+3)%3)*3**i,0);
  const add=(a,b)=>code(A[a].map((x,i)=>x+A[b][i]));
  const neg=a=>code(A[a].map(x=>-x)), sub=(a,b)=>add(a,neg(b));
  const mul=(a,b)=>{
    const w=Array(2*m-1).fill(0);
    for(let i=0;i<m;i++) for(let j=0;j<m;j++)w[i+j]+=A[a][i]*A[b][j];
    for(let i=2*m-2;i>=m;i--)for(let j=0;j<m;j++)w[i-m+j]-=w[i]*p[j];
    return code(w.slice(0,m));
  };
  const plus=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>add(a,b)));
  const times=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>mul(a,b)));
  const n=Array.from({length:q},(_,a)=>neg(a)), sq=times.map((row,a)=>row[a]);
  const cu=times.map((row,a)=>row[sq[a]]);
  const inv=times.map((row,a)=>a===0?0:row.indexOf(1));
  assert(inv.slice(1).every(x=>x>0),'field check: all nonzeros invert');
  const cubeRoot=Array.from({length:q},(_,a)=>cu.indexOf(a)); assert(cubeRoot.every(x=>x>=0));
  const trace=Array.from({length:q},(_,a)=>{let x=a,s=0;for(let i=0;i<m;i++){s=plus[s][x];x=cu[x];}return s;});
  assert(trace.every(x=>x<3));
  const squares=new Set(sq.slice(1));
  const chi=x=>x===0?0:squares.has(x)?1:-1;
  const quadraticChoices=Array.from({length:q},(_,u)=>{
    const roots=new Set(Array.from({length:q},(_,x)=>n[plus[sq[x]][times[u][x]]]));
    return Array.from({length:q},(_,v)=>v).filter(v=>!roots.has(v));
  });
  const cubicIrr=Array.from({length:q},(_,b)=>{
    const hasRoot=new Set(Array.from({length:q},(_,x)=>n[plus[cu[x]][times[b][x]]]));
    return Array.from({length:q},(_,e)=>!hasRoot.has(e));
  });
  let targets=0, covariances=0;
  const matrix=Array.from({length:q},()=>Array(q).fill(0));
  for(let c=0;c<q;c++){
    const U=Array(q).fill(0);
    for(let d=0;d<q;d++){
      let R=0;
      for(let u=0;u<q;u++)for(const v of quadraticChoices[u])if(cubicIrr[plus[c][n[u]]][plus[d][n[v]]])R++;
      matrix[c][d]=R;
      const b=plus[cubeRoot[plus[sq[c]][n[d]]]][n[c]];
      let zero=0,L=0;
      for(let a=1;a<q;a++) if(trace[plus[a][times[b][inv[a]]]]===0)zero++;
      for(let x=0;x<q;x++)if(plus[cu[x]][plus[sq[x]][plus[times[c][x]][d]]]===0)L++;
      const K=(3*zero-(q-1))/2;
      const H=b===0?1:squares.has(b)?(trace[sq.indexOf(b)]===0?2:-1):0;
      assert.equal(H,L-1); assert.equal(6*R,(q-1)**2+K+q*H);
      U[b]=6*R-(q-1)**2;
      targets++;
    }
    assert.equal(U.reduce((x,y)=>x+y,0),0);
    for(let h=0;h<q;h++){
      let C=0;for(let b=0;b<q;b++)C+=U[b]*U[plus[b][h]];
      assert.equal(C,q*(h===0?q*q-1:-(q+1)+(m%2===0?2*q*chi(h):0)));
      covariances++;
    }
  }
  let frozenCubic=0;
  for(let u=0;u<q;u++){
    let actual=0;
    for(const v of quadraticChoices[u]){
      let hasRoot=false;
      for(let x=0;x<q;x++)if(plus[cu[x]][plus[n[sq[x]]][plus[n[times[u][x]]][plus[1][n[v]]]]]===0){hasRoot=true;break;}
      if(!hasRoot)actual++;
    }
    const a=plus[u][1];
    if(a===0){assert.equal(actual,0);frozenCubic++;continue;}
    let zero=0;for(let t=1;t<q;t++)if(trace[plus[t][times[a][inv[t]]]]===0)zero++;
    const K=(3*zero-(q-1))/2;
    const H=squares.has(a)?(trace[sq.indexOf(a)]===0?2:-1):0;
    assert.equal(6*actual,q+K+H-chi(a));frozenCubic++;
  }
  console.log('F_'+q+': '+frozenCubic+' exact T^3+1 (characteristic-three) slice checks.');
  let transverse=0, translationPairs=0;
  for(let d=0;d<q;d++){
    assert.equal(6*matrix.reduce((sum,r)=>sum+r[d],0),q*(q*q-2*q+chi(d)+(d===0?q:0)));
    transverse++;
  }
  const pmf=new Map();for(const v of matrix[0])pmf.set(v,(pmf.get(v)||0)+1);
  for(const [a,b] of [[1,0],[2,1],[q-1,q-2]]){
    const joint=new Map();
    for(let c=0;c<q;c++)for(let d=0;d<q;d++){
      const key=matrix[c][d]+','+matrix[plus[c][a]][plus[d][b]];
      joint.set(key,(joint.get(key)||0)+1);translationPairs++;
    }
    assert.equal(joint.size,pmf.size**2);
    for(const [u,Nu] of pmf)for(const [v,Nv] of pmf)assert.equal(joint.get(u+','+v),Nu*Nv);
  }
  console.log('F_'+q+': '+transverse+' fixed-d means; '+translationPairs+' translations contributing to exact independent joint distributions.');
  console.log('F_'+q+': '+targets+' target counts; '+covariances+' fixed-c shift covariance checks; no discrepancy.');
}
