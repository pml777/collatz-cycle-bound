"""Bind the manuscript and Lean constants to the arithmetic of the frozen tables."""
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
import csv
from datetime import time
from decimal import Decimal
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions")

root = Path(__file__).resolve().parent
code = root / 'code'
sys.path.insert(0,str(code))
with redirect_stdout(StringIO()):
    import inputs
    import ordered_cuts as run
    import single_rows as single
    import limits as double

seed = inputs.SEEDS
shifts = inputs.SHIFTS
lift = inputs.lift

def transcript(name, *args):
    out = subprocess.check_output([sys.executable,'-B',code/(name+'.py'),*args])
    assert out == (code / (name+'.txt')).read_bytes(), name
    return out.decode()


def tables():
    for suffix, kind in [('rows','single_rows'),('mix','double_rows')]:
        assert (code/f'ordered_cuts.{suffix}').read_bytes() == (code/f'{kind}.parts').read_bytes()
    ones = single.readparts((code/'ordered_cuts.rows').read_bytes())
    with redirect_stdout(StringIO()):
        twos = double.mixed((code/'ordered_cuts.mix').read_bytes())
    assert single.ROWS + ones + twos + inputs.TWO + inputs.SMALL + lift.PLAN == run.grid
    assert len(run.grid)==141 and len(ones)==9 and len(twos)==2
    # Match the complete partition, including the mandatory width rounding.
    for t,name in [(1,'parts'),(4,'mix')]:
        lines=(code/f'lift.{name}').read_text().splitlines()
        expected=[]
        for kind,n,e in lift.PLAN:
            if kind!=t:
                continue
            width=1+(e-64)*1000//1585
            if t==4:
                width=width//8*8
            start=1+e*1000//1585
            for index,b in enumerate(range(start,n+1,width),1):
                expected.append((n,e,b,min(b+width-1,n)) if t==1 else (n,e,width,index))
        assert expected==[tuple(map(int,s.split()[0:4] if t==1 else s.split()[2:6])) for s in lines]
    assert len(expected)==269
    assert sum(len((code/name).read_bytes().splitlines()) for name in (
        'single_rows.parts','double_rows.parts','extra_double.parts',
        'extra_single.parts','lift.parts','lift.mix'))==4874
    inputs.check((root/'lean'/'Runs.lean').read_text())
    inputs.check_heights((root/'lean'/'Cuts.lean').read_text())


def timings(tex):
    with (root/'timings.csv').open(newline='') as stream:
        values=list(csv.DictReader(stream))
    assert len(values)==10
    small=values[:3]
    assert [int(r['precision']) for r in small]==[269149924,305078441,341006958]
    def elapsed(row):
        return Decimal(row['seconds_excluding_admission'])
    assert elapsed(small[0])<3600<elapsed(small[1])<elapsed(small[2])
    workers=values[3:]
    assert sorted(row['group'] for row in workers)==['type1']*4+['type4']*3
    def seconds(stamp):
        t=time.fromisoformat(stamp)
        return t.hour*3600+t.minute*60+t.second
    for r in workers:
        assert abs(seconds(r['finish_cet'])-seconds(r['start_cet'])-elapsed(r))<1
    span=max(seconds(r['finish_cet']) for r in workers)-min(seconds(r['start_cet']) for r in workers)
    assert span==4471 and max(map(elapsed,workers))<3600
    content=' '.join(tex.split())
    for duration in [*map(elapsed,small),min(map(elapsed,workers)),max(map(elapsed,workers))]:
        minute,sec=divmod(duration,60)
        assert f'{minute} min {sec:.2f} s' in content
    assert f'{span//60} min {span%60} s' in content
    print('Timing comparisons retain the overrun row and separate job times from batch span.')


def profiles():
    """Compare two implementations of the recurrence at each initial height."""
    margins = []
    for j,b in seed:
        for i,s in shifts:
            q = j + run.M - s
            cap,split = run.cap(q,b)
            assert min(double.actual(q,b,run.grid)[0][:144])==(cap,split)
            margins.append((run.records[i][0]-cap,j,i,split))
    assert len(margins)==72 and min(margins)[0]>5*10**16
    assert min(margins)[1:]==(188,96,98)
    print('Rows',len(run.grid),'floor',inputs.FLOOR,'least margin, j, interval, split',min(margins))
    return min(margins)


def numbers(row):
    return [int(x) for x in row.split()]


def manuscript(tex, arithmetic, margin):
    floor = 243 + run.M
    assert re.findall(r'\\newcommand\{\\runfloor\}\{(\d+)\}',tex)==[str(floor)]
    assert re.findall(r'\\newcommand\{\\normbudget\}\{(\d+)\}',tex)==['242']
    assert r'\newcommand{\paperauthor}{P. Levchenko}' in tex
    assert r'\edef\runbudget{\number\numexpr\runfloor-1\relax}' in tex
    assert r'\edef\offsetruns{\number\numexpr\runbudget-\normbudget\relax}' in tex
    assert 'no general lower bound on computation time' in ' '.join(tex.split())
    assert 'No preprint result or table is an input' in ' '.join(tex.split())
    assert not re.search(r'\b(first|best|record)\b',tex,re.I)
    for phrase in (r'\texttt{Runs.run\_bound}', r'\texttt{Cuts.arithmetic}',r'\texttt{bash verify.sh}',
                   r'\texttt{python3 -B replay.py controls}',r'\texttt{python3 -B replay.py all}',
                   r'\texttt{python3 -B check.py}',r'{rs381}',r'{rs414}',r'{rs277}',r'{rs206}',r'{rs421}'):
        assert phrase in tex, phrase
    timings(tex)
    cost = floor-1
    plain = re.sub(r'(?<=\d)\\?,(?=\d{3}(?:\D|$))','',tex)
    def printed(value):
        assert re.search(r'(?<!\d)'+str(value)+r'(?!\d)',plain),value
    rows = [tuple(y.strip().replace(',','') for y in x.strip()[:-2].split('&'))
            for x in tex.splitlines() if '&' in x and x.strip().endswith('\\\\')]
    def row(*fields):
        wanted = tuple(map(str,fields))
        assert rows.count(wanted)==1, wanted
    for j,b in seed:
        row(j,b,*(run.cap(j+run.M-s,b)[1] for _,s in shifts))
    printed(margin[0])
    cap,split=run.cap(cost-48,81)
    assert split==127
    printed(run.records[93][0]-cap-24*run.cap(cost//2,81)[0])
    marks = {93:(81,25),94:(81,12),97:(81,1),98:(82,1),99:(83,1),100:(89,1),101:(200,1)}
    for i in range(93,102):
        k = run.records[i][0]
        lo = Fraction(run.F*run.g.gap(*run.records[i if i<101 else -1]),run.Q)
        prices = [v[2] for v in rows if len(v)==6 and v[:2]==(str(i),str(k))]
        assert len(prices)==1
        price = Fraction(1,10**27) if prices[0]==r'\(10^{-27}\)' else Fraction(prices[0])
        assert 0<price<lo
        b,m = marks.get(i,('---','---'))
        shift=dict(shifts).get(i)
        label='---' if shift is None else str(shift) if shift>=0 else f'${shift}$'
        row(i,k,prices[0],b,m,label)
        if i in marks:
            assert 2*(m-1)+Fraction(2*(cost//2-m+1),2**(b-70)) < price
        elif i==95:
            assert 6+Fraction(8,16)+Fraction(2*(cost//2-7),2**23)<price
        else:
            assert Fraction(2,16)+Fraction(8,128)+Fraction(2*(cost//2-5),2**23)<price

    blocks = [numbers(s) for s in (code/'ordered_cuts.rows').read_text().splitlines()]
    for n,e in run.extra:
        group = [v for v in blocks if v[:2]==[n,e]]
        width = group[0][3]-group[0][2]+1
        assert all(v[3]==min(v[2]+width-1,n) for v in group)
        row(n,e,width,len(group),sum(v[6] for v in group))

    appendix = []
    for line,tri in zip(run.parts[::2],run.parts[1::2]):
        j,_,_,n,e,d,*_ = line.split()
        i,_,k,f,w,r,*_ = tri.split()
        assert (j,n)==(i,k)
        appendix.append((j,n,e,d,f,w,r))
    for quad in run.quads:
        j,_,n,f,w,r,*_ = quad.split()
        appendix.append((j,n,'---','---',f,w,r))
    assert appendix == [v for v in rows if len(v)==7 and v[0].isdigit()]
    def additional(data,expected):
        section=tex.split(r'\label{sec:rows}',1)[1]
        pairs=[tuple(map(int,line.strip()[:-2].split('&'))) for line in section.splitlines()
               if re.fullmatch(r'\d+(?:\s*&\s*\d+){5}\\\\',line.strip())]
        assert len(pairs)==16
        selected=pairs[:13] if data==1 else pairs[13:]
        assert [(data,v[i],v[i+1]) for i in (0,2,4) for v in selected]==expected
    additional(1,inputs.SMALL+lift.PLAN[:25])
    additional(4,lift.PLAN[25:])
    for name,key in [('extra_single.parts','14 type~1'),('lift.parts','25 type~1')]:
        lines=(code/name).read_text().splitlines()
        row(key,len(lines),sum(int(s.split()[6]) for s in lines),'---')
    extra=(code/'extra_double.parts').read_text().splitlines()
    last=(code/'lift.mix').read_text().splitlines()
    for val in map(int,last[-1].split()[-3:]):
        printed(val)
    mix = (code/'ordered_cuts.mix').read_text().splitlines()
    for lines,key,cols in [(extra,'Two refined type~4',(0,-3,-2)),
                           (last,'Nine type~4',(0,-3,-2)),
                           (mix,'Two additional type~4',(0,-3,-2)),
                           (run.parts[::2],'35 paired type~4',(-4,-3,-2)),
                           (run.parts[1::2],r'35 for \(\mathcal W_3\)',(-4,-1,-2)),
                           (run.quads,r'Six for \(\mathcal W_4\)',(-4,-1,-2))]:
        row(key,*(sum(int(s.split()[idx]) for s in lines) if idx else len(lines) for idx in cols))

    prefix = (code/'ordered_cuts.prefix').read_text().splitlines()
    assert len(prefix)==3 and prefix[2]=='LIMIT 100000001'
    for s in prefix[:2]:
        f = s.split()
        def field(name):
            return int(f[f.index(name)+1])
        assert field('survived')==0 and field('max_k')<1000
        row(field('B'),f.index('nodes')-2,field('nodes'),field('exact'),field('max_k'),0)
    # The next-budget witness is open. The limited traversal supplies no exclusion.
    h = run.cuts(shifts)
    count = run.estimate(74,run.schedule(h,243,74))
    assert count>100000000
    for value in (count,(count+3599)//3600,100000001):
        printed(value)
    for b in (81,70):
        value = single.sharp(run.grid,floor,b)
        assert f'actual{b} {value} ' in arithmetic
        row(b,'Completed rows',value)
    top = [max(n for kind,n,e in run.grid if kind==t) for t in (1,4)]
    _,heights,_=double.actual(floor,70,run.grid,ideal=[(1,1,top[0]),(4,1,top[1])],restrict=True)
    relaxed=sum(heights[floor-2*j]//run.D for j in range(1,floor//2+1))
    row(70,'Relaxed',relaxed)
    assert relaxed > 2*run.K-run.T
    printed(relaxed-(2*run.K-run.T))
    q=188+run.M+1
    lengths=double.actual(q,9529,run.grid)[0]
    assert len(lengths)==201 and all(v>run.K for v,i in lengths)
    printed(min(lengths)[0])
    def weight_test(s1,s4):
        return double.actual(q,9529,run.grid,price1=lambda n:lift.weight(n,s1),
                             price4=lambda n:lift.weight(n,s4))[0]
    for cap in (269149924,lift.S1):
        estimate,split=min(weight_test(cap,lift.S4))
        assert estimate>run.K and split==99
        printed(estimate)
    for t,lo,hi in ((1,300937258,90),(4,30087151,88)):
        def test(s):
            return weight_test(s,lift.S4) if t==1 else weight_test(lift.S1,s)
        assert min(test(lo-1))[0]>=run.K>min(test(lo))[0]
        assert min(i for value,i in test(lo) if value<run.K)==hi
        printed(lo)
    for kind,label,start in [(1,'Type 1',1),(1,'Type 1',top[0]+1),
                             (4,'Either type',1),(4,'Either type',top[1]+1)]:
        required,split,_=double.limit(q,9529,run.grid,kind,start)
        row(label,start,required,split)
    # This row tests numerical sufficiency only and is absent from the certificate.
    n,e=564945766,88626689
    assert (1,n,e) not in run.grid
    blocks,peak,visits=single.proposed(n,e)
    assert blocks==10
    slack,j,b,i,p=double.anchors(run.grid+[(1,n,e)],run.M+1)
    assert slack>5*10**16 and (j,b,i,p)==(188,9529,96,99)
    for val in (n,e,peak,visits,slack):
        printed(val)
    print('Manuscript matches nine intervals, 72 splits, 41 ordered updates, 4,874 added blocks,')
    print('two completed traversals, one bounded probe and the next-budget comparisons.')


def main():
    arithmetic = transcript('lift','--receipts')
    transcript('extensions','--both')
    transcript('row_cost')
    transcript('ordered_cuts')
    transcript('limits','--arithmetic')
    tables()
    print('Five transcripts and the numerical inputs to both Lean files match.')
    manuscript((root/'runs.tex').read_text(),arithmetic,profiles())
    print('Arithmetic and receipt checks passed. The numerical searches require separate replay.')


if __name__ == '__main__':
    main()
