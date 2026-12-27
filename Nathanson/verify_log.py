#!/usr/bin/env python3
"""Match archived sources to the build log. This is an integrity check only."""
from pathlib import Path
import hashlib, sys, re
sys.dont_write_bytecode = True
import check

root = Path(__file__).resolve().parent
def require(ok, err):
    if not ok:
        raise SystemExit(err)
log = (root/'verification'/'sumsets.log').read_text(encoding='utf-8')
order, _ = check.resolve('sumsets')
n = len(order)
files = re.findall(r'^\[(\d+)/(\d+)\] (\S+\.lean) sha256=([0-9a-f]{64})$',log,re.M)
require(len(files)==n,'module count')
for idx, ((mod, p), (i,num,f,d)) in enumerate(zip(order.items(), files), 1):
    require((int(i),int(num),f)==(idx,n,p.as_posix()),f'order: {p}')
    require(hashlib.sha256((root/'sumsets'/p).read_bytes()).hexdigest()==d, f'hash: {p}')
for pattern in [r'^Replaying (\S+) with leanchecker-paranoid$',r'^replaying (\S+)$']:
    require(re.findall(pattern,log,re.M)==list(order),'replay list')
audit = re.findall(r'^(\w+) (\d+) declarations, (\d+) theorem entries$',log,re.M)
require(len(audit)==n and set(m for m,_,_ in audit)==set(order),'audit list')
ds=sum(int(d) for _,d,_ in audit)
ts=sum(int(t) for _,_,t in audit)
require(f'AUDIT PASS {n} modules, {ds} kernel declarations, {ts} theorem entries.' in log,'audit')
deps=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log)
for dep in deps:
    require({a.strip() for a in dep.split(',') if a.strip()}<=check.AXIOMS,dep)
count=len(deps)+log.count('does not depend on any axioms')
require(log.rstrip().endswith(f'PASS sumsets, {n} modules, {count} axiom reports'),'completion')
for name in ['Nathanson.problem_two','Nathanson.problem_six','Nathanson.CardinalBounds.problem_two_nonempty']:
    require(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,name)
require(not re.search(r'\bsorryAx\b|\berror:|\bwarning:|\bexception:|PANIC',log),'diagnostics')
print(f'PASS {n} source digests, {n} replays, {count} explicit axiom reports')
print(f'PASS audit counts, {ds} kernel declarations, {ts} theorem entries')
print('PASS main statements and optional nonempty-member version')
print('PASS source policy scan (proof placeholders and restricted declarations)')
print('Integrity check only. Use check.py sumsets --replay to recompile and replay.')
