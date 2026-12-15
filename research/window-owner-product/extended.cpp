#include <algorithm>
#include <cstdint>
#include <cmath>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using u64=uint64_t;
using u128=__uint128_t;
constexpr u64 S=1000000000000ULL;
static void ck(bool b){if(!b)throw runtime_error("check failed");}
struct Bounds{
 u64 lo=0,hi=0;
 void add(u64 count,u64 d){lo+=count*(S/d);hi+=count*((S+d-1)/d);}
};
static void run(u64 n,int Y){
 int D=sqrtl(n-1);while((u64)(D+1)*(D+1)<n)++D;while((u64)D*D>=n)--D;
 vector<uint8_t> prime(D+1,1),eligible(D+1),selected(D+1);
 vector<vector<int>> hits(D+1);
 vector<int> owner(D+1,-1);
 for(int p=2;p<=D;p++)if(prime[p]){
  if(p<=D/p)for(int j=p*p;j<=D;j+=p)prime[j]=0;
  if(n%p)for(int d=n%p;d<=D;d+=p)hits[d].push_back(p);
 }
 for(int d=1;d<=D;d++){
  eligible[d]=gcd(n,(u64)d)==1;
  if(!eligible[d])continue;
  selected[d]=none_of(hits[d].begin(),hits[d].end(),[&](int p){return owner[p]>=0;});
  if(selected[d])for(int p:hits[d]){ck(owner[p]<0);owner[p]=d;}
 }
 Bounds actual,old,tariff,count,uncollided;
 u64 overflow_windows=0;
 for(int L=Y+1;L<=D;L+=Y+1){
  int U=min(L+Y,D),rows=0,blocked=0,labels=0;
  vector<u64> tariffs;
  u128 cap=1;bool overflow=false;
  for(int d=L;d<=U;d++)if(eligible[d]){
   ++rows; if(!selected[d])++blocked;else actual.add(1,d);
   // In a width-Y eligible window, every prime divisor is >Y.
   // A factor absent from the truncated sieve must exceed D.
   u64 t=hits[d].empty()?u64(D)+1:u64(hits[d][0]);
   ck(t>u64(Y)); tariffs.push_back(t);
  }
  sort(tariffs.begin(),tariffs.end());
  for(int d=L;d<=U;d++)if(eligible[d]){
   bool has=false;
   for(int p:hits[d])if(owner[p]>=0&&owner[p]<L){
    ck(owner[p]<d);++labels;has=true;
    u64 g=gcd(n-owner[p],u64(d-owner[p]));
    u64 power=1;while(g%p==0){power*=p;g/=p;}
    if(cap>~u128(0)/power)overflow=true;
    else if(!overflow)cap*=power;
   }
   ck(has==!selected[d]);
  }
  u128 power=1;int k=0;
  while(k<rows&&power<=cap/u64(Y+1)){power*=Y+1;++k;}
  u128 cost=1;int kt=0;
  while(kt<rows&&cost<=cap/tariffs[kt]){cost*=tariffs[kt];++kt;}
  if(overflow){++overflow_windows;k=kt=rows;} // conservative zero credit
  ck(blocked<=k&&blocked<=kt&&blocked<=labels&&kt<=k);
  old.add(rows-k,U);tariff.add(rows-kt,U);count.add(max(0,rows-labels),U);
  uncollided.add(rows-blocked,U);
 }
 cout<<Y<<","<<D;
 for(auto b:{actual,old,tariff,count,uncollided})cout<<","<<b.lo<<","<<b.hi;
 cout<<","<<overflow_windows<<"\n";
}
int main(){
 cout<<"Y,D,actual_lo,actual_hi,uniform_lo,uniform_hi,tariff_lo,tariff_hi,labels_lo,labels_hi,exact_count_lo,exact_count_hi,overflow_windows\n";
 u64 n=1;for(int Y:{2,3,5,7,11,13,17,19,23,29,31,37}){n*=Y;if(Y>=5)run(n,Y);}
}
