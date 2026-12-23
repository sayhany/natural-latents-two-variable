"""Emit a sharded verifier for the family with just one diagonal cell."""
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().with_name("source.py")
src = subprocess.check_output([sys.executable, "-B", str(base)]).decode()

def change(x,y):
    global src
    assert src.count(x)==1
    src=src.replace(x,y)

change("long long cap=0;",r"""
// The only diagonal cell is (0,0).  Compare the offset-one bit string
// with each image under transposition and reflection through zero.
bool canonical(const Mask& m) {
    uint64_t high=0;
    for(int i=0;i<N;++i) high=2*high+(m[i*N+(i+1)%N]>=0);
    for(int d : {1,-1}) for(bool swap : {false,true}) {
        uint64_t low=0;
        for(int i=0;i<N;++i) {
            int x=(N+d*i)%N,y=(N+d*(i+1))%N;
            low=2*low+(m[swap ? y*N+x : x*N+y]==1);
        }
        if(low>high) return false;
    }
    return true;
}
long long cap=0;""")
change("if(!fam.propagate(mask))","if(!fam.propagate(mask) || !canonical(mask))")
change("int first=argc",r"""constexpr int bits=10, shards=1<<bits;
    constexpr int pos[bits]={0,1,4,8,12,16,20,24,28,32};
    int first=argc""")
change("argc>2 ? atoi(argv[2]):int(all.size());","argc>2 ? atoi(argv[2]):shards;")
change("end<=(int)all.size()", "end<=shards")
change("auto f=all[i];",r"""auto f=all[812];
        assert(f.d==0 && f.run==1 && f.gap==N-1);
        Mask mask=f.root();
        for(int b=0;b<bits;++b) {
            int z=pos[b]*N+(pos[b]+1)%N;
            assert(0<=z && z<K && !mask[z]);
            mask[z]=(i&(1<<b)) ? 1 : -1;
        }""")
change("prove(f,f.root(),init)","prove(f,mask,init)")
sys.stdout.write(src)
