import M27

set_option autoImplicit false
namespace Oda.Concrete.White
variable {d m n : ℤ} {A B C : ℤ → ℤ}

namespace Cluster
variable (H:Cluster d A B C)
include H

theorem cap : A 1<d-1:=by have :=H.first; have := H.y; have := H.z; omega

theorem no_tie (ha:A m=d-1) (hb:B m=d-1) : False:=by
  have :=H.a.pos
  have he:=mt (H.a.zero m).mpr (by omega)
  have hx:=H.a.neg he
  have hy:=H.b.neg he
  have :=H.x;have :=H.y
  rcases H.one_small (-m) (by omega) (by omega) with hm|hm|hm <;> omega

theorem no_one (ha:A m=d-1) (hb:B m=1) : False:=by
  have p:=H.a.pos
  have h: A (-m)=1:=by have :=H.a.neg (m:=m) (by intro e;have:=(H.a.zero m).mpr e;omega);omega
  have hm : B 1*m ≡ 1 [ZMOD d]:=by
    show (B 1*m)%d=1%d
    rw [←H.b.eq m, hb, Int.emod_eq_of_lt (by omega) p]
  have hh : A 1 + B 1 ≡ 0 [ZMOD d]:=by
    have am : A 1 * -m ≡ 1 [ZMOD d]:= by
      show (A 1 * -m)%d=1%d
      rw[←H.a.eq (-m),h,Int.emod_eq_of_lt (by omega) p]
    have f:=(hm.mul_left (A 1)).symm.trans (by
      show A 1 * (B 1 * m) ≡ -(B 1 * 1) [ZMOD d]
      rw [show A 1 * (B 1 * m)=-(B 1*(A 1 * -m)) by ring]
      exact (am.mul_left _).neg)
    simpa using f.add (Int.ModEq.refl (n:=d) (B 1))
  have t:=H.first;have :=H.z;have :=H.x;have :=H.y
  have hh':(A 1+B 1)%d=0%d:=hh
  rw[Int.emod_eq_of_lt (by omega) (by omega),Int.zero_emod] at hh'
  omega

theorem special : ∃ m, A m=d-1 ∧ 1<B m ∧ B m<d-1 ∧ 1<C m ∧ C m<d-1:=by
  have :=H.a.pos
  obtain ⟨m,h⟩:=H.a.surj (j:=d-1) (by omega) (by omega)
  have hn:=mt (H.a.zero m).mpr (by omega)
  have :=mt (H.b.zero m).mp hn
  have :=mt (H.c.zero m).mp hn
  have := H.b.lo m;have :=H.c.lo m;have :=H.b.hi m;have :=H.c.hi m
  have :B m≠1:=H.no_one h;have :B m≠d-1:=H.no_tie h
  have :C m≠1:=H.swap.no_one h;have :C m≠d-1:=H.swap.no_tie h
  exact ⟨m,h,by omega⟩

end Cluster

end Oda.Concrete.White

