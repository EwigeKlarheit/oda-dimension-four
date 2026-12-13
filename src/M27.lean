import M26

set_option autoImplicit false
namespace Oda.Concrete.White
variable {d m n : ℤ} {A B C : ℤ → ℤ}

namespace Cluster
variable (H:Cluster d A B C)
include H

theorem rot : Cluster d B C A :=
  ⟨H.b,H.c,H.a,H.y,H.z,H.x,fun m e=>by have := H.law m e;omega⟩

theorem swap : Cluster d A C B :=
  ⟨H.a,H.c,H.b,H.x,H.z,H.y,fun m e=>by have := H.law m e;omega⟩

theorem first : A 1+B 1+C 1=d+1:=by
  have e : 1%d=1:=Int.emod_eq_of_lt (by omega) H.a.pos
  have :=H.law 1 (by omega);omega

theorem one_small (m:ℤ) (hA:A m≠0) (h:A m≠ A 1) :
    (A m<A 1 ∧ B 1<B m ∧ C 1<C m) ∨
    (A 1<A m ∧ B m<B 1 ∧ C 1<C m) ∨
    (A 1<A m ∧ B 1<B m ∧ C m<C 1):=by
  have hn:=mt (H.a.zero _).mpr hA
  have he:=mt H.a.same.mpr h
  rw[Int.emod_eq_of_lt (by norm_num) H.a.pos] at he
  have hpos:=Int.emod_nonneg m (ne_of_gt (lt_trans zero_lt_one H.a.pos))
  have hhi:=Int.emod_lt_of_pos m (lt_trans zero_lt_one H.a.pos)
  have he' : (m-1)%d=m%d-1:=by
    rw[Int.sub_emod, Int.emod_eq_of_lt (a:=1) (by norm_num) H.a.pos,
       Int.emod_eq_of_lt (by omega) (by omega)]
  have h1:=H.first
  have hm:=H.law m hn
  have hp:=H.law (m-1) (by omega)
  have hb : B m ≠ B 1 :=fun e=>h (H.a.same.mpr (H.b.same.mp e))
  have hc : C m ≠ C 1 :=fun e=>h (H.a.same.mpr (H.c.same.mp e))
  have ha:=H.a.add (m-1) 1
  have hb':=H.b.add (m-1) 1
  have hc':=H.c.add (m-1) 1
  rw [sub_add_cancel] at ha hb' hc'
  have ao:=H.a.lo (m-1);have ah:=H.a.hi (m-1)
  have bo:=H.b.lo (m-1);have bh:=H.b.hi (m-1)
  have co:=H.c.lo (m-1);have ch:=H.c.hi (m-1)
  omega

end Cluster

end Oda.Concrete.White

