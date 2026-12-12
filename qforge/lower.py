"""Executable gate dictionary. The checker compares local matrices from QASM."""
from collections import Counter
from functools import lru_cache


@lru_cache(maxsize=32768)
def expand(op):
    g, *w = op
    if g in ('x','cx'):
        return (op,)
    a,b,t = w
    if g == 'ccx':
        return (('h',t), ('cx',b,t), ('tdg',t), ('cx',a,t), ('t',t),
                ('cx',b,t), ('tdg',t), ('cx',a,t), ('t',b), ('t',t),
                ('h',t), ('cx',a,b), ('t',a), ('tdg',b), ('cx',a,b))
    if g == 'unand':
        return (('h',t), ('measure',t), ('if_cz',a,b), ('if_x',t))
    clean = (('h',t), ('cx',b,t), ('tdg',t), ('cx',a,t), ('t',t),
             ('cx',b,t), ('tdg',t), ('cx',a,t), ('t',t), ('h',t), ('s',t))
    if g == 'and':
        return clean
    r0 = (('sdg',t),) + clean
    if g == 'r0':
        return r0
    if g == 'r1':
        adj = {'sdg':'s','s':'sdg','t':'tdg','tdg':'t'}
        return tuple((adj.get(name,name),*w) for name,*w in reversed(r0))
    raise ValueError(g)


def line(gate):
    op, *w = gate
    name = {'measure':'m = measure','if_cz':'if (m == 1) cz','if_x':'if (m == 1) x'}.get(op,op)
    return name+' '+', '.join(f'q[{i}]' for i in w)+';'


def qasm(n, ops):
    lines = ['OPENQASM 3.0;', 'include "stdgates.inc";', f'qubit[{n}] q;']
    if any(g[0]=='unand' for g in ops):
        lines.append('bit m;')
    for i, op in enumerate(ops):
        lines.append(f'// {i}')
        lines.extend(map(line,expand(tuple(op))))
    return '\n'.join(lines)+'\n'


def count(n,ops):
    # Independent of the QASM parser. One classical bit is reused in program
    # order. Count both conditional gates at every measurement (worst path).
    hist = Counter()
    depths = [[0,0] for _ in range(n+1)]
    for macro in ops:
        for name,*w in expand(tuple(macro)):
            hist[name] += 1
            if name in ('measure','if_x','if_cz'):
                w.append(n)
            ends = [max(depths[q][i] for q in w)+d
                    for i,d in enumerate((1,int(name in ('t','tdg'))))]
            for q in w:
                depths[q] = ends
    d, td = map(max,zip(*depths))
    return dict(logical_qubits=n, gates=sum(hist.values()), measurements=hist['measure'],
                feedforward=hist['if_x']+hist['if_cz'], counts=dict(hist),
                t=hist['t']+hist['tdg'], depth=d,t_depth=td)
