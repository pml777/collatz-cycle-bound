"""Recompute the finite inputs of the conditional integer theorem."""
from pathlib import Path
import sys
import re
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'code'))
import ordered_cuts as run
from ordered_cuts import g
import lift as lift
from extensions import TWO, SMALL, load_grid

if not __debug__:
    raise RuntimeError("Enable assertions")

SHIFTS = [(94,10),(95,5),(96,0),(97,-10),(98,-10),(99,-10),(100,-10),(101,-19)]
SEEDS = [(187,9529),(188,9529),(191,5990),(192,5990),(195,3758),
         (196,3758),(199,2351),(200,2351),(204,1469)]
# A single manuscript macro, cross-checked against the independently filed budgets.
def read_floor():
    tex = (root/'runs.tex').read_text()
    values = re.findall(r'^\\newcommand\{\\runfloor\}\{(\d+)\}',tex,re.M)
    assert len(values)==1
    floor = int(values[0])
    data = (root/'code'/'lift.txt').read_text()
    assert re.findall(r'^BUDGET (\d+) normalized (\d+)$',data,re.M) == [
        (str(floor-1),'242'),(str(floor),'243')]
    return floor


FLOOR = read_floor()
OFFSET = FLOOR - 1 - 242


def complete():
    # Keep the older drivers unchanged. Install the complete grid in this
    # process before any calls to their cached capacity functions.
    base = load_grid('--both')
    assert base == run.grid and len(base) == 91 and run.M == 10
    lift.one()
    lift.two()
    rows = base + TWO + SMALL + lift.PLAN
    assert len(set(rows)) == len(rows) == 141
    run.grid[:] = rows
    run.M = OFFSET
    run.heights.cache_clear()
    run.cap.cache_clear()


complete()


def pair(cut):
    p,q,a,d=1,1,2,1
    while q+d<cut:
        if g.gap(q+d,p+a)>0:
            a,d=a+p,q+d
        else:
            p,q=p+a,q+d
    assert a*q==p*d+1 and p*g.h2<q*g.l3 and 0<g.gap(d,a)
    return (cut,p,q,a,d)

def inputs():
    assert run.M==OFFSET and len(run.grid)==141
    cost=242+run.M
    h=run.cuts(SHIFTS)
    assert h[233]==93 and h[224]==280
    assert run.schedule(h,242,74)==[77,77,77,77,78,82,87,93,98,103,154]
    assert run.schedule(h,240,77)==[77,77,78,82,87,93,98,103,154]
    out=[]
    for i in range(93,103):
        w=pair(run.records[i][0] if i<102 else 2**160)
        assert (w[4],w[3])==run.records[i-1 if i<102 else -1]
        out.append(f'def w{i} : Pair := ⟨{", ".join(map(str,w))}⟩')
    out+=['','-- Height, group budget, maximum odd departures.',
          'inductive Entry : Nat → Nat → Nat → Prop where']
    for b in (74,77,81,82,83,89,93,200):
        c,_=run.cap(cost//2,b)
        out.append(f'  | short{b} : Entry {b} {cost//2} {c}')
    for i,m,b in [(93,25,81)]:
        q=cost-2*m+2
        c,_=run.cap(q,b)
        out.append(f'  | long{i} : Entry {b} {q} {c}')
    out+=['','-- Padding M minus the signed shift, reduction index, height and largest cap.',
          'inductive Anchor : Nat → Nat → Nat → Nat → Prop where']
    for i,s in SHIFTS:
        assert all(h[j]==b for j,b in SEEDS)
        pad=run.M-s
        jmax=224 if i==101 else 233
        c=max(run.cap(j+pad,b)[0] for j,b in SEEDS)
        assert c+5*10**16<run.records[i][0]
        out.append(f'  | a{i} : Anchor {pad} {jmax} {h[jmax]} {c}')
    return '\n'.join(out)+'\n'

def height_data():
    def show(items):
        return '[\n  '+',\n  '.join('⟨'+', '.join(map(str,row))+'⟩' for row in items)+']'
    starts=[(j,h,*(run.cap(j+run.M-s,h)[0] for _,s in SHIFTS)) for j,h in SEEDS]
    windows=[]
    for row,tri in zip(run.parts[::2],run.parts[1::2]):
        j,tag,kind,n,e,*_=row.split()
        i,name,k,f,_,first,*_=tri.split()
        assert (tag,kind,name,i,k)==('PASS','4','TRI',j,n)
        windows.append((j,n,first,e,f))
    for row in run.quads:
        j,name,n,f,_,first,*_=row.split()
        assert name=='QUAD'
        windows.append((j,n,first,0,f))
    assert len(windows)==41 and len(run.quads)==6
    pre=(root/'code'/'ordered_cuts.prefix').read_text().splitlines()
    def schedule(i,b):
        left=pre[i].split(' nodes ')[0].split()
        assert left[:3]==['B',str(b),'cuts']
        return str(list(map(int,left[3:])))
    return '\n'.join([
        'def seeds : List Seed := '+show(starts),
        'def windows : List Window := '+show(windows),
        'def prefix74 : List Nat := '+schedule(0,74),
        'def prefix77 : List Nat := '+schedule(1,77),
        *(f'def max{i} : Nat := '+str(max(row[j] for row in starts)) for j,i in enumerate(range(94,102),2)),
        *(f'def lower{i} : Nat := '+str(run.records[i][0]) for i in range(94,102))])+'\n'

def check_heights(source):
    assert source.count('-- BEGIN DATA\n')==source.count('-- END DATA\n')==1
    assert source.split('-- BEGIN DATA\n')[1].split('-- END DATA\n')[0]==height_data()

def check(source):
    for name,value in [('L',g.l2),('U',g.h2),('L3',g.l3),('U3',g.h3),('runFloor',FLOOR)]:
        assert re.findall('^def '+name+r' : Nat := (\d+)$',source,re.M)==[str(value)],name
    assert source.count('-- BEGIN DATA\n')==source.count('-- END DATA\n')==1
    assert source.split('-- BEGIN DATA\n')[1].split('-- END DATA\n')[0]==inputs()

if __name__=='__main__':
    check((root/'lean'/'Runs.lean').read_text())
    check_heights((root/'lean'/'Cuts.lean').read_text())
    print('Lean inputs match the complete tables, including all ten rational witnesses.')
