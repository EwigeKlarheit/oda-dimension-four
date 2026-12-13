import M35

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem alt (x:L4) (j:Fin 4) :
    res X P x j + res X P (-x) j = 0 ∧ res X P x j=0 ∨
    res X P x j + res X P (-x) j = vol X P ∧ res X P x j≠0:=by
  simp only [res,map_neg,Pi.neg_apply,Int.neg_emod]
  have :=H.pos
  by_cases hd:vol X P∣num X P x j
  · simp[hd,Int.emod_eq_zero_of_dvd hd]
  rw[if_neg hd]
  have : num X P x j % vol X P ≠0:=mt Int.dvd_of_emod_eq_zero hd
  omega

theorem half (h:res X P x i≠0) : (∑j,res X P x j)=2*vol X P ∧ ∀j,res X P x j≠0:=by
  have hh:=H.alt x i
  have :=H.hi x i
  have ha:=H.floor h
  have hb:=H.floor (x:=-x) (i:=i) (by omega)
  have bound(j:Fin 4) (_:j∈Finset.univ) : res X P x j + res X P (-x) j ≤ vol X P:=by
    have := H.alt x j;have :=H.pos; omega
  have he : (∑j,(res X P x j+res X P (-x) j))=(∑ _j:Fin 4,vol X P):=by
    apply le_antisymm (Finset.sum_le_sum bound)
    rw[Finset.sum_add_distrib];simp;omega
  have hc:=(Finset.sum_eq_sum_iff_of_le bound).mp he
  rw[Finset.sum_add_distrib] at he;simp at he
  refine ⟨by omega,?_⟩
  intro j;have := hc j (Finset.mem_univ _);have :=H.alt x j;have :=H.pos;omega

theorem same_zero (h:vol X P∣num X P x i) (j:Fin 4) : vol X P∣num X P x j:=by
  by_contra e
  exact (H.half (x:=x) (i:=j) (mt Int.dvd_of_emod_eq_zero e)).2 i (Int.emod_eq_zero_of_dvd h)

end Peak

end Oda.Concrete.White

