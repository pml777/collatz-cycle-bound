"""Run individual primary checks or the complete numerical replay."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

root = Path(__file__).resolve().parent
code = root / 'code'
sys.path.insert(0, str(code))
from verify_rows import build

programs = dict(lifted='double_rows', single='single_rows', double='double_rows', jump='prefix',
                pair='base_rows', tri='triples', quad='quadruples')


def driver(name, *args):
    run([sys.executable, '-B', '-u', code / (name + '.py'), *args], check=True)


def controls(exe):
    """Match one small successful row per checker and deliberately weak rows."""
    driver('single_rows', '--control', exe['single'])
    driver('ordered_cuts', '--control', exe['jump'])
    driver('lift', '--control-two', exe['lifted'])
    parts = (code / 'ordered_cuts.parts').read_text().splitlines()
    parts += (code / 'ordered_cuts.quad').read_text().splitlines()
    for name, tag, weak, clue in [('double','PASS','4 80 4 1 1 1','HIT 4 80 4 3 3'),
                                  ('pair','PASS','4 80 4 1','HIT 4 80 4 3 3'),
                                  ('tri','TRI','120 50 42 1','collision'),
                                  ('quad','QUAD','120 50 42 1','collision')]:
        bad = run([exe[name]], input=weak+'\n', text=True, capture_output=True)
        assert bad.returncode == 1 and clue in bad.stderr, (name, bad)
        # Use the full row at j=233 or the last four-group replacement.
        label = '234' if tag == 'QUAD' else '233'
        rows = [s for s in parts if s.split()[:2] == [label,tag]]
        assert len(rows) == 1
        data = ' '.join(rows[0].split()[2:6]) + '\n'
        ok = run([exe[name]], input=data, text=True, capture_output=True, check=True)
        assert ok.stdout == rows[0].split(' ',1)[1] + '\n'
        print('CONTROL',name,'rejected',repr(weak),'and matched',ok.stdout.strip(),flush=True)
    print('Small controls passed. Full numerical replay is separate.')


def replay(stage, jobs, work):
    tasks = ['base','single','double','lift','windows','prefix'] if stage == 'all' else [stage]
    needed = {'base':[], 'controls':list(programs), 'single':['single'],
              'double':['double'], 'lift':['lifted'], 'windows':['pair','tri','quad'], 'prefix':['jump']}
    exe = {}
    for task in tasks:
        for name in needed[task]:
            exe[name] = work / name
            if name == 'lifted':
                run(['g++','-std=c++17','-O3','-DEXTENDED_HEIGHT',code/'double_rows.cpp',
                     '-lgmpxx','-lgmp','-o',exe[name]], check=True)
            else:
                build(programs[name], exe[name])
        if task == 'base':
            driver('verify_rows', '--jobs', str(jobs))
        elif task == 'controls':
            controls(exe)
        elif task == 'single':
            driver('single_rows', '--replay', exe['single'], str(jobs))
            driver('extensions', '--replay', exe['single'])
            driver('lift', '--replay-one', exe['single'])
        elif task == 'double':
            driver('limits', '--replay-extended', exe['double'])
        elif task == 'lift':
            driver('lift', '--replay-two', exe['lifted'])
        elif task == 'windows':
            driver('ordered_cuts', '--rows', exe['pair'], exe['tri'], exe['quad'])
        elif task == 'prefix':
            driver('ordered_cuts', '--prefix', exe['jump'])
        print('Finished',task,flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=['controls','base','single','double','windows','prefix','all'])
    parser.add_argument('--jobs', type=int, default=1, help='parallel base or single-descent parts')
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error('Use a positive number of jobs')
    with TemporaryDirectory() as work:
        replay(opts.stage, opts.jobs, Path(work))
