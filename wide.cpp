// Fixed-point residual iteration. Subtracting the same bias from each state
// preserves every Bellman residual. Each state and read action uses integers.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
#include <thread>
#include <fstream>
#include <stdexcept>
#include <string>
int main(int argc,char**argv){
 if(argc!=7)throw std::runtime_error("wide width Y-lookahead iterations threads scale output-or-dash");
 int w=std::stoi(argv[1]),h=std::stoi(argv[2]),rounds=std::stoi(argv[3]),threads=std::stoi(argv[4]),q=std::stoi(argv[5]);
 if(w<1||h<0||2*w-1+h>31||threads<1||threads>8||q<2||q>100000)throw std::runtime_error("range");
 unsigned n=1U<<w,k=1U<<h,mask=n-1;
 auto key=[&](unsigned x,unsigned y){if(x>=n/2){x^=mask;y^=k-1;}return (size_t(x)*k+y)*n;};
 size_t count=size_t(n/2)*k*n;
 // Center the residual around half the number of active row increments.
 std::vector<int16_t> v(count),u(count);
 std::vector<int> pop(n),cent(n);for(unsigned s=0;s<n;s++){pop[s]=__builtin_popcount(s);cent[s]=q*pop[s]/2;}
 int lo=0,hi=0,done=0;
 for(int t=1;t<=rounds;t++){
  std::vector<int> mins(threads,INT32_MAX),maxs(threads,INT32_MIN);
  // Center using the integer update at the state (0,0,0).
  int xfirst=v[key(0,0)]+v[key(n/2,0)];
  int yfirst=h?v[key(0,0)+1]+v[key(0,k/2)+1]+2*cent[1]:v[1]+v[0]+cent[1];
  int bias=std::max(xfirst,yfirst)>>1;
  auto sweep=[&](int worker){
   int low=INT32_MAX,high=INT32_MIN;
   for(unsigned x=(n/2)*worker/threads;x<(n/2)*(worker+1)/threads;x++)
    for(unsigned y=0;y<k;y++){
     auto a=key(x>>1,y),b=key((x>>1)+n/2,y),e=key(x,y>>1),f=key(x,h?((y>>1)+k/2):0),i=key(x,y);
     for(unsigned s=0;s<n;s++){
      unsigned r=s>>1;int xx=(s&1)*2*q+v[a+r]+v[b+r]+2*cent[r];
      auto upd=[&](unsigned bit){unsigned z=s|(bit?x:mask^x);return z&~(z-(2*s+1));};
      unsigned j=upd(y&1),l=h?j:upd(1);
      int yy=v[e+j]+v[f+l]+cent[j]+cent[l];
      int best=std::max(xx,yy)-2*cent[s];int gain=best-2*v[i+s];
      low=std::min(low,gain);high=std::max(high,gain);
      int next=(best>>1)-bias;if(next < INT16_MIN || next>INT16_MAX)std::abort();u[i+s]=int16_t(next);
     }
    }
   mins[worker]=low;maxs[worker]=high;
  };
  std::vector<std::thread> pool;for(int m=1;m<threads;m++)pool.emplace_back(sweep,m);sweep(0);for(auto &th:pool)th.join();
  lo=*std::min_element(mins.begin(),mins.end());hi=*std::max_element(maxs.begin(),maxs.end());done=t;
  if(t%10==0){std::fprintf(stderr,"w=%d h=%d t=%d lo=%.8f hi=%.8f\n",w,h,t,double(lo)/q,double(hi)/q);std::fflush(stderr);}
  if(hi-lo<=6 || t==rounds)break;v.swap(u);
 }
 std::printf("w=%d h=%d states=%zu iter=%d lo=%d hi=%d denom=%d interval=[%.9f,%.9f]\n",w,h,count,done,lo,hi,q,double(lo)/q,double(hi)/q);
 if(std::string(argv[6])!="-"){std::ofstream out(argv[6],std::ios::binary);out.write(reinterpret_cast<const char*>(v.data()),v.size()*sizeof(int16_t));if(!out)throw std::runtime_error("write");}
}
