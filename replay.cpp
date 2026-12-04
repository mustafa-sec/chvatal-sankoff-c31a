// Independent integer certificate verifier. No value-iteration code is shared.
// Read little-endian signed 16-bit entries. Update Y by the textbook cell recurrence.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <limits>
#include <string>
#include <stdexcept>
#include <vector>
int main(int argc,char**argv){
 if(argc!=7)throw std::runtime_error("replay W h q required_lower_num residual_table dense|pruned:cap:tail:price");
 unsigned w=std::stoul(argv[1]),h=std::stoul(argv[2]);int q=std::stoi(argv[3]),required=std::stoi(argv[4]);std::string mode=argv[6];
 if(w<1||w>20||h<1||h>6||q<=0)throw std::runtime_error("parameters");
 unsigned n=1u<<w,ny=1u<<h,all=n-1;
 int cap=w,tail=w,price=0;bool pruned=mode!="dense";
 if(pruned && (sscanf(mode.c_str(),"pruned:%d:%d:%d",&cap,&tail,&price)!=3||cap<1||tail<1||price<=0))throw std::runtime_error("mode");
 std::vector<unsigned> active,rank(n,UINT32_MAX),shift(n);std::vector<int> bias(n);
 for(unsigned s=0;s<n;s++){
  if(!pruned||(!(s&1)&&__builtin_popcount(s)<=cap&&__builtin_popcount(s>>(w/2))<=tail)){rank[s]=active.size();active.push_back(s);}
  while(rank[s>>shift[s]]==UINT32_MAX)++shift[s];
  auto d=shift[s];bias[s]=(q*__builtin_popcount(s>>d))/2 + q*__builtin_popcount(s&((1u<<d)-1))-int(d)*price;
 }
 unsigned depth=pruned?w:0;std::vector<std::vector<int16_t>> vals(depth+1);std::vector<size_t> sizes(depth+1);
 for(unsigned j=0;j<=depth;j++){sizes[j]=std::lower_bound(active.begin(),active.end(),n>>j)-active.begin();vals[j].resize(sizes[j]*ny*std::max(1u,(n>>j)/2));}
 std::ifstream input(argv[5],std::ios::binary);
 if(!input.read(reinterpret_cast<char*>(vals[0].data()),vals[0].size()*2)||input.peek()!=EOF)throw std::runtime_error("certificate file length");
 if constexpr(__BYTE_ORDER__!=__ORDER_LITTLE_ENDIAN__)for(auto &v:vals[0])v=__builtin_bswap16(v);
 auto raw=[&](unsigned level,unsigned word,unsigned y,unsigned r){
  unsigned maxword=(n>>level)-1;
  if((word^maxword)<word){word^=maxword;y^=ny-1;}
  return int(vals[level][(size_t(word)*ny+y)*sizes[level]+r]);
 };
 auto floorhalf=[](int a){return a>=0?a/2:-((-a+1)/2);};
 for(unsigned j=1;j<=depth;j++)for(unsigned x=0;x<std::max(1u,(n>>j)/2);x++)for(unsigned y=0;y<ny;y++)for(unsigned r=0;r<sizes[j];r++)
  vals[j][(size_t(x)*ny+y)*sizes[j]+r]=floorhalf(raw(j-1,x,y,r)+raw(j-1,x+(n>>j),y,r));
 auto value=[&](unsigned x,unsigned y,unsigned s){unsigned d=shift[s];return int(bias[s])+raw(d,x>>d,y,rank[s>>d]);};
 // Entry maps eight column gradients and eight equality bits plus initial vertical
 // gain to eight new gradients and the outgoing vertical gain.
 std::vector<unsigned> lut(2*256*256);
 for(unsigned eq=0;eq<256;eq++)for(unsigned s=0;s<256;s++)for(unsigned init=0;init<2;init++){
  unsigned past=0,cur=init,enc=0;for(unsigned i=0;i<8;i++){
   unsigned old=past+((s>>i)&1);unsigned next=std::max({cur,old,past+((eq>>i)&1)});
   enc|=(next-cur)<<i;cur=next;past=old;
  }lut[(eq*256+s)*2+init]=enc+((cur-past)<<8);
 }
 int low=INT32_MAX,high=INT32_MIN,minv=INT32_MAX,maxv=INT32_MIN;
 uint64_t checks=0,xwins=0,extreme=0;
 for(unsigned x=0;x<n/2;x++)for(unsigned y=0;y<ny;y++){
  unsigned eq=y&1?x:all^x;
  for(unsigned s=0;s<n;s++){
   unsigned ns=0,c=0;
   for(unsigned o=0;o<w;o+=8){unsigned z=lut[(((eq>>o)&255)*256+((s>>o)&255))*2+c];ns|=(z&255)<<o;c=z>>8;}
   ns&=all;
   int v=value(x,y,s);minv=std::min(minv,v);maxv=std::max(maxv,v);
   int a=2*q*(s&1)+value(x/2,y,s/2)+value(x/2+n/2,y,s/2);
   int b=value(x,y/2,ns)+value(x,y/2+ny/2,ns);
   int g=(pruned&&shift[s]?a:std::max(a,b))-2*v;
   low=std::min(low,g);high=std::max(high,g);
   if(g<required)++extreme;
   xwins+=((pruned&&shift[s])||a>=b);++checks;
  }
 }
 std::printf("states=%llu X_actions=%llu min=%d max=%d required=%d q=%d V_min=%d V_max=%d violations=%llu\n",(unsigned long long)checks,(unsigned long long)xwins,low,high,required,q,minv,maxv,(unsigned long long)extreme);
 return extreme?1:0;
}
