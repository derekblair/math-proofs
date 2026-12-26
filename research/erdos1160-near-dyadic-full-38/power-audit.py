import ast,sys
source=open(sys.argv[1],encoding="utf-8").read()
seen=0
def checked(base,exp):
 global seen
 assert type(base) is int and type(exp) is int and exp>=0,(base,exp)
 seen+=1
 return pow(base,exp)
class Powers(ast.NodeTransformer):
 def visit_BinOp(self,node):
  self.generic_visit(node)
  if isinstance(node.op,ast.Pow):
   return ast.copy_location(ast.Call(func=ast.Name(id="checked",ctx=ast.Load()),args=[node.left,node.right],keywords=[]),node)
  return node
exec(compile(ast.fix_missing_locations(Powers().visit(ast.parse(source))),sys.argv[1],"exec"))
print("CHECKED-INTEGER-POWERS",seen)
