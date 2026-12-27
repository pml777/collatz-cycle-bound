"""Supplement after inspecting the filed source. No XF3 code is imported.
Complete the line accounting with the combined driver's finite self-test
settings. independent.py and open_grid.cpp establish the actual bounds.
"""
from pathlib import Path
from independent import read, FILES, spec, coeffs, delta, B, cap_arc, arcs, low_arc, STAR
root=Path(__file__).parent
base=1<<64

def control(c,N,E):
    checked=0
    start=E*200//317+1
    width=max(0,(E-64)*200//317)+1
    for b in range(start,N+1,width):
        j=min(N-b,width-1)
        m=N+E-b-j+3
        mod=1<<m
        w=min(60,m-(N-b+(117*j+199)//200+1))
        assert w>1
        sums=[0]*(m+2)
        for d in range((m+1)//2):
            # Direct inverses at every d. Compare to the rounded product,
            # formed as a single mathematical integer, separately by sign.
            real=c*pow(3,-b-1-d,mod)%mod
            q=d-d%40
            val=c*pow(3,-b-40-q,mod)%(1<<(m-2*q))
            mult=3**(q+39-d)
            assert (real-mult*val)%(1<<(m-2*q))==0
            for a in range(2,((m-1)//d if d else m+1)+1):
                for sign,sh in ((1,a*d),(-1,a*d+a-1)):
                    true=(real<<(sh+64))//mod%base
                    truncated=(val<<(sh+128))//mod
                    obs=(truncated*mult//base)%base
                    assert (true-obs)%base in (0,1)
                    checked+=1
                    sums[a]+=sign*obs
                tol=1<<(64-w)
                err=2*(d+1)
                if (sums[a]+err)%base<=tol+2*err:
                    return checked,False
    return checked,True

def audit():
    # The previously checked scalar rows are reused only after ensuring
    # their full text and original positions match.
    scalar={}
    for s in (root/'arithmetic.log').read_text().splitlines():
        if s.startswith('PASS '):
            _,tag,num,txt=s.split(' ',3)
            key=tag,int(num)
            assert key not in scalar
            scalar[key]=txt
    assert len(scalar)==75
    grid=iter((root/'grid.out').read_text().splitlines())
    total_checked=0
    control_rows=[]
    for c in (1,5,-1):
        for N,E,expected in [(8,8,True),(1024,180,True),(80,4,False)]:
            number,verdict=control(c,N,E)
            assert verdict==expected
            total_checked+=number
        control_rows.append(f'WORD CHECK {c} cumulative {total_checked} hit and miss PASS')
    print(*control_rows,sep='\n')
    assert total_checked==300768
    for lev,tag in enumerate(FILES):
        expect=[]
        if lev==1: expect.append('INPUT rows checked against original SPEC '+str(len(spec[0])))
        if lev==2:
            for i,name in enumerate(FILES[:2]):
                expect.append(f'INPUT Q298_{name}_XF3.txt matched rows {len(spec[i])}')
            expect.append(scalar.pop((tag,3)))
            expect.extend(control_rows)
        totals=[0,0,0]
        for c1,t1,n1,e1 in spec[lev]:
            c,t,n,u,i,j,A,d,r=map(int,next(grid).split())
            assert (c,t,n,u-n)==(c1,t1,n1,e1)
            if lev<2:
                expect.extend([f'CERTIFY {c} {t} {n} {u-n}',f'GRID {c} {t} {n} {u} {i} {j}'])
            else:
                assert j==0
                expect.extend([f'CHECK {n} {u-n}',f'BOUND {n} {u} {i} {A} {d} {r}'])
                totals=[a+b for a,b in zip(totals,(i,d,r))]
        if lev==2:
            expect.append('CERTIFIED %d blocks, divisions, windows %d %d %d'%(len(spec[2]),*totals))
        actual=read(tag)
        while len(expect)<len(actual):
            expect.append(scalar.pop((tag,len(expect)+1)))
        for row,(want,got) in enumerate(zip(expect,actual,strict=True),1):
            assert want==got,(tag,row,want,got)
        print(tag, len(expect),'lines identical, including all progress counts')
    assert not scalar and next(grid,None) is None
    # 9.5. Monotonicity check for the chord and a lower estimate that
    # only uses the individual arc. See U4's replay note.
    A,D=coeffs(delta,211)
    assert B<A[2]<1001*B//1000 and 17*B<10*A[3]<18*B and A[4]>3*B
    assert min(A[4:])>3*B and 2*delta<B
    for lev,G in ((1,211),(2,216)):
        j=arcs(lev,1,70,delta,G,True)[0][-1]
        assert cap_arc(lev,70,G,1)>=j>=low_arc(lev,G)>STAR[0]
        print('budget',G,'b=70 single arc lower',low_arc(lev,G),'individual',j,'chord',cap_arc(lev,70,G,1))
if __name__=='__main__':
    assert __debug__
    audit()
