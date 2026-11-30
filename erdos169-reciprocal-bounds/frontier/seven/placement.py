from itertools import combinations_with_replacement

def first_safe(old, width):
    """An upper bound on the first new term of a seven-term crossing."""
    highest = old[-1][1]
    for t in range(1, 7):
        for chain in combinations_with_replacement(old, t):
            step_lo = 1
            step_hi = width // (6-t) if t<6 else old[-1][1]
            for j,(lo_j,hi_j) in enumerate(chain):
                for i in range(j):
                    lo_i,hi_i = chain[i]
                    span = j-i
                    step_lo = max(step_lo, -((hi_i-lo_j)//span))
                    step_hi = min(step_hi, (hi_j-lo_i)//span)
            if step_lo<=step_hi:
                highest = max(highest,min(hi+(t-i)*step_hi for i,(_,hi) in enumerate(chain)))
    return highest+1

def head_intervals(h):
    place=7**(h-1)
    suffix=5*(place-1)//6
    return [(1+a*place,1+a*place+suffix) for a in range(6)]

def supports(head, rows, depth=4):
    if len(rows)<=depth: return head+rows
    return [(1,rows[-depth-1][1])]+rows[-depth:]

def place(spec,depth=4):
    head=head_intervals(spec['h'])
    rows=[]
    for row in spec['stages']:
        d,m=row['d'],row['m']
        b=3*m+1+m%2
        width=2*m*(b**d-1)//(b-1)
        L=first_safe(supports(head,rows,depth),width)
        rows.append((L,L+width))
    return rows

def verify_joins(spec,rows,depth=4):
    """Test feasibility of the intersection for starting value and positive step."""
    head=head_intervals(spec['h'])
    for j,(lo,hi) in enumerate(rows):
        old=supports(head,rows[:j],depth)
        assert old[-1][1]<lo
        for t in range(1,7):
            for assigned in combinations_with_replacement(old,t):
                intervals=assigned+((lo,hi),)*(7-t)
                lower=1
                upper=hi
                for ix,(lj,uj) in enumerate(intervals):
                    for kx in range(ix):
                        li,ui=intervals[kx]
                        stride=ix-kx
                        lower=max(lower,-((ui-lj)//stride))
                        upper=min(upper,(uj-li)//stride)
                assert lower>upper,(j,t,assigned,lower,upper)
