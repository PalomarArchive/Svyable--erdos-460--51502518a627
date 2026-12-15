#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using I = std::uint32_t;

U primorial(unsigned y) {
    U n = 1;
    for (unsigned k = 2; k <= y; ++k) {
        bool prime = true;
        for (unsigned j = 2; j*j <= k; ++j) if (k % j == 0) prime = false;
        if (prime) n *= k;
    }
    return n;
}

// Only primes 2p < D can appear twice: eligible offsets are odd, so a
// repeated divisor p of their marks must divide half their difference.
void audit(unsigned y) {
    const U n = primorial(y);
    I D = std::sqrt(static_cast<long double>(n-1));
    while (U(D+1)*(D+1) < n) ++D;
    while (U(D)*D >= n) --D;
    const I P = D / 2;
    std::vector<bool> composite(P+1);
    std::vector<I> ps;
    for (I p=3; p<=P; p+=2) if (!composite[p]) {
        if (U(p)*p<=P) for (I q=p*p; q<=P; q+=2*p) composite[q]=true;
        if (n%p) ps.push_back(p);
    }
    std::vector<I> owners(ps.size());
    std::vector<bool> forced(ps.size());
    std::vector<I> rows; // packed records: offset, count, prime indices
    U rejects=0, accepts=0, count_eligible=0;
    constexpr I block=1u<<18;
    constexpr I nil=~I(0);
    std::vector<I> head(D/(2*block)+2,nil), link(ps.size()), next(ps.size());
    auto schedule = [&](I idx, I j) {
        if (2*U(j)+1>D) return;
        const I b=j/block;
        next[idx]=j;
        link[idx]=head[b];
        head[b]=idx;
    };
    for (I i=0; i<ps.size(); ++i) {
        I d=n%ps[i];
        if(d%2==0) d+=ps[i];
        schedule(i,(d-1)/2);
    }
    for (I start=1; start<=D; start+=2*block) {
        I k=std::min(block, (D-start)/2+1);
        std::vector<std::vector<I>> marks(k);
        std::vector<bool> eligible(k,true);
        for (I p=3; p<=y; p+=2) if (n%p==0) {
            I shift=(p-start%p)%p;
            if (shift%2) shift+=p;
            for (I j=shift/2; j<k; j+=p) eligible[j]=false;
        }
        const I j0=(start-1)/2;
        for (I idx=head[j0/block]; idx!=nil;) {
            const I following=link[idx];
            I j=next[idx]-j0;
            for (; j<k; j+=ps[idx])
                if (eligible[j]) marks[j].push_back(idx);
            schedule(idx,j+j0);
            idx=following;
        }
        for (I j=0; j<k; ++j) if (eligible[j]) {
            ++count_eligible;
            const I d=start+2*j;
            std::vector<I> blockers;
            for (I i : marks[j]) if (owners[i]) blockers.push_back(i);
            if (blockers.empty()) {
                ++accepts;
                for (I i : marks[j]) owners[i]=d;
            } else {
                ++rejects;
                if (blockers.size()==1) forced[blockers[0]]=true;
                else {
                    rows.push_back(d);
                    rows.push_back(blockers.size());
                    rows.insert(rows.end(),blockers.begin(),blockers.end());
                }
            }
        }
    }
    if (rejects+accepts!=count_eligible) throw std::runtime_error("eligibility mismatch");
    U residual=0;
    for (std::size_t j=0; j<rows.size();) {
        const I d=rows[j++], len=rows[j++];
        const auto a=rows.begin()+j;
        j+=len;
        if (std::any_of(a,a+len,[&](I i){return forced[i] || owners[i]==1;})) continue;
        ++residual;
        std::vector<I> ids(a,a+len);
        std::sort(ids.begin(),ids.end());
        std::cout << "row " << y << " " << d;
        for(I i:ids) std::cout << " " << ps[i] << ":" << owners[i];
        std::cout << "\n";
    }
    std::cout << "summary " << y << " " << D << " " << accepts << " "
              << rejects << " " << residual << "\n";
}

int main(int argc,char** argv) {
    for(int i=1;i<argc;++i){
       const unsigned y=std::stoul(argv[i]);
       if(y<2 || y>47) throw std::runtime_error("supported: 2 <= Y <= 47");
       audit(y);
    }
}
