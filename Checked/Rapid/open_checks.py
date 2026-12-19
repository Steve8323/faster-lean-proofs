"""Check the new recursive lowering for all arguments, including a different state update."""
import bench as m
b=m.b


def cases():
    for tag,defs in [('original',b.inputs),
                     ('changed',[s.replace('= 0 then a\n  else wfGcd b (a % b)',
                                          '= 0 then a + b\n  else wfGcd (a * 2 + b) (a % b)') for s in b.inputs])]:
        query=b.goal('GCD')
        before=m.generate('direct',query,defs).split('namespace Item')[0]
        after=m.generate('optimized',query,defs).split('namespace Item')[0].split('public section')[1]
        assert 'WellFounded.Nat.fix' in after and 'Nat.mod_lt' in after
        if tag=='changed':assert 'Nat.mul' in after
        both=before+after.replace('TinyVM.Bench','Other')
        src=both+"\ntheorem same : TinyVM.Bench.wfGcd = Other.wfGcd := by rfl'\n"
        yield tag,src,True
        wrong=src.replace('⟨a, b⟩','⟨b, a⟩')
        assert src!=wrong
        yield 'wrong-'+tag,wrong,False
