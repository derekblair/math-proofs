#pragma once
// A family of exact companion masks. At an internal trie node, put the
// most frequent optional bit in the constrained branch; a node also
// accumulates all bits mandatory in its subgroup. Since adding matched
// atoms only shrinks permissible profiles, no descendant can recover a
// rich line after the current exact allowed mask has lost all lines.
struct RichTrie {
 struct Node{
  U add{};
  int a=-1,b=-1;
  std::vector<int> ids;
 };
 std::vector<Node>T;
 std::vector<Part>P;
 int build(std::vector<int> I,U decided){
  int p=T.size();
  T.push_back({});
  U all=~U(0);for(int i:I)all&=P[i].f;all&=~decided;
  T[p].add=all;decided|=all;
  int freq[64]{};
  for(int i:I)for(U f=P[i].f&~decided;f;f&=f-1)++freq[countr_zero(f)];
  int bit=-1,ct=0;
  for(int i=0;i<64;i++)if(freq[i]>ct){ct=freq[i];bit=i;}
  if(ct==0){T[p].ids=std::move(I);return p;}
  if(ct==int(I.size()))abort();
  std::vector<int>A,B;
  for(int i:I)((P[i].f>>bit)&1?A:B).push_back(i);
  int a=build(std::move(A),decided),b=build(std::move(B),decided|(U(1)<<bit));
  T[p].a=a;T[p].b=b;
  return p;
 }
 explicit RichTrie(std::vector<Part> p):P(std::move(p)){
  std::vector<int>I;for(int i=0;i<P.size();i++)I.push_back(i);
  if(I.empty())abort();
  if(build(std::move(I),0)!=0)abort();
 }
 static F allowed(F touched){
  for(U &x:touched.b)x=~x;
  return touched;
 }
 template<class H>
 void visit(int node,const std::array<F,64>&atoms,F used,H& out,uint64_t&calls)const{
  auto const&n=T[node];++calls;
  for(U f=n.add;f;f&=f-1)used.add(atoms[countr_zero(f)]);
  F m=allowed(used);if(!rich(m))return;
  for(int i:n.ids)out(P[i],m);
  if(n.a>=0)visit(n.a,atoms,used,out,calls);
  if(n.b>=0)visit(n.b,atoms,used,out,calls);
 }
 template<class H>
 void runClosed(std::array<F,64> const& atoms,H out,uint64_t&calls) const {
  visit(0,atoms,F{},out,calls);
 }
 template<class H>
 void run(std::array<F,64> atoms,H out,uint64_t&calls) const {
  for(F &a:atoms)a.add(tr(a,tau));
  visit(0,atoms,F{},out,calls);
 }
};
