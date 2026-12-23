"""Generate the sharded version of the same integer proof for family 813."""
from pathlib import Path
import subprocess
import sys

src = Path(__file__).resolve().with_name('source.py')
code = subprocess.check_output([sys.executable, '-B', str(src)]).decode()

def replace(old,new):
    global code
    if code.count(old)!=1:
        raise ValueError(old)
    code=code.replace(old,new)

replace('long long cap=0;',r'''
// Only the lexicographically greatest diagonal among its rotations and
// reversals is needed. Compare an upper bound with a lower bound.
bool canonical(const Mask& m) {
    uint64_t high=0;
    for(int i=0;i<N;++i)high=2*high+(m[i*(N+1)]>=0);
    for(int j=0;j<N;++j) if(m[j*(N+1)]==1) {
        for(int d : {1,-1}){
            uint64_t low=0;
            for(int i=0;i<N;++i)low=2*low+(m[((j+N+d*i)%N)*(N+1)]==1);
            if(low>high)return false;
        }
    }
    return true;
}
long long cap=0;''')
replace('if(!fam.propagate(mask))','if(!fam.propagate(mask) || !canonical(mask))')
replace('int first=argc',r'''constexpr int bits=10, shards=1<<bits;
    constexpr int pos[bits]={3,4,6,8,12,16,20,24,28,31};
    int first=argc''')
replace('argc>2 ? atoi(argv[2]):int(all.size());',
        'argc>2 ? atoi(argv[2]):shards;')
replace('end<=(int)all.size()', 'end<=shards')
replace('auto f=all[i];',r'''auto f=all[813];
        assert(f.d==0 && f.run==2 && f.gap==0);
        Mask mask=f.root();
        for(int b=0;b<bits;++b){
            int z=pos[b]*(N+1);
            assert(0<=z && z<K && !mask[z]);
            mask[z]=(i&(1<<b)) ? 1:-1;
        }''')
replace('prove(f,f.root(),init)','prove(f,mask,init)')
sys.stdout.write(code)
