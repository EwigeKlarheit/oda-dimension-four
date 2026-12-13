import M29

set_option autoImplicit false
namespace Oda.Concrete.White
variable {d m n : ℤ} {A B C : ℤ → ℤ}

/-- Scarf's three-wheel obstruction: no lattice-free residue table
can avoid a pair of mutually opposite barycentric coordinates. -/
theorem scarf (a:Wheel d A) (b:Wheel d B) (c:Wheel d C)
    (law:∀m,m%d≠0→A m+B m+C m=d+m%d) : A 1=1∨B 1=1∨C 1=1:=by
  by_contra! e
  have :=a.first;have :=b.first; have :=c.first
  have H:Cluster d A B C:=⟨a,b,c,by omega,by omega,by omega,law⟩
  obtain ⟨l,hl,bl,_,cl,_⟩:=H.special
  obtain ⟨m,hm,cm,_,am,_⟩:=H.rot.special
  obtain ⟨n,hn,an,_,bn,_⟩:=H.rot.rot.special
  have :=a.pos;have :=H.cap
  by_cases h:B l<B 1
  · exact H.cycle l m n hl h ⟨bl,cl⟩ hm ⟨cm,am⟩ hn ⟨an,bn⟩
  have :=H.one_small l (by omega) (by omega)
  exact H.swap.cycle l n m hl (by omega) ⟨cl,bl⟩ hn ⟨bn,an⟩ hm ⟨am,cm⟩

end Oda.Concrete.White

