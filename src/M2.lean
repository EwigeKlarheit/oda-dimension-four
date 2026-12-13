import M1

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

omit [Fintype I] in
theorem Zone.shelf (H:S.Zone z i c (embed x)) : S.sl i x=0:=by
  have :=H.1
  rw [val_int] at this;exact_mod_cast this

theorem Outside.passage (R:S.Outside z i) (c:Bool) {d:R4} (hd:d≠0) (hi:S.normal i d=0) :
    ∃x:L4,S.Zone z i (!c) (embed x) ∧ ∃t:ℝ,0≤t ∧ S.Zone z i c (embed x+t • d):=by
  cases c
  · obtain ⟨u,hu,x,hx,he,hq⟩:=R.forward d hd hi
    have hs:S.val (embed (z-x)) i=0:=by rw [val_int,sl_sub,R.one,he];norm_num
    refine ⟨z-x,⟨hs,?_⟩,u,hu,⟨by rw [val_shift,hs,hi];ring,?_⟩⟩
    · simpa using (show embed x∈hull V from one_site.mp hx)
    change embed (z-x)+u • d∈hull V
    rw [map_sub,sub_add_eq_add_sub];exact hq
  obtain ⟨u,hu,x,hx,he,hq⟩:=R.backward (-d) (neg_ne_zero.mpr hd) (by rw [map_neg,hi,neg_zero])
  have hs:S.val (embed x) i=0:=by rw [val_int,he,Int.cast_zero]
  refine ⟨x,⟨hs,one_site.mp hx⟩,u,hu,⟨by rw [val_shift,hs,hi];ring,?_⟩⟩
  change embed z-(embed x+u • d) ∈ hull V
  rw [show embed z-(embed x+u • d)=embed z+u • (-d)-embed x by rw [smul_neg];abel]
  exact hq

theorem Seal.aim (A:S.Seal z i B N T) (R:S.Outside z i) (c:Bool) :
    S.Aim i (fun a:{a//B a=c}=>N a):=by
  intro d hd hi
  obtain ⟨x,hx,u,hu,hp⟩:=R.passage c hd hi
  obtain ⟨a,ha⟩:=A.bars _ hx.shelf
  have he:B a=c:=by
    by_contra hh
    have :B a=(!c):=by cases h:B a <;> cases c <;> simp_all
    exact ha.not_gt ((A.valid a).site (this.symm ▸ hx))
  refine ⟨⟨a,he⟩,?_⟩
  have hu':=A.valid a _ (he.symm ▸ hp)
  rw [map_add,extend_at,map_smul,smul_eq_mul] at hu'
  exact lt_of_not_ge (fun hh=>hu'.not_ge ((Int.cast_le.mpr ha).trans (le_add_of_nonneg_right
    (mul_nonneg hu hh))))

end Oda.Concrete.Smooth

