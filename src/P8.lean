import P7

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {b : Bool}

omit [Fintype I] in
/-- An absent lattice site in the supporting hyperplane admits a strict
test with an integral normal, for either of the two actual bodies. -/
theorem missing_row (hz : S.sl i x = 0) (miss : ¬ S.LowSite z i b x) :
    ∃ n : L4 →+ ℤ, S.Legal z i b n (n x) := by
  have h : (if b then embed z - embed x else embed x) ∉ hull V :=
    fun h => miss ⟨by rw [val_int,hz,Int.cast_zero],h⟩
  rw [S.exact_hull] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  cases b
  · refine ⟨S.row j,fun p hp => ?_⟩
    change (S.height j:ℝ) < extend (S.row j) (embed x) at hj
    rw [extend_at] at hj
    exact ((S.exact_hull p).mp hp.2 j).trans_lt hj
  refine ⟨-S.row j,fun p hp => ?_⟩
  have he := (S.exact_hull (embed z - p)).mp hp.2 j
  change (S.height j:ℝ) < extend (S.row j) (embed z - embed x) at hj
  rw [map_sub,extend_at,extend_at] at hj
  rw [map_sub,extend_at] at he
  rw [map_neg,LinearMap.neg_apply,AddMonoidHom.neg_apply,Int.cast_neg]
  linarith only [he,hj]

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o u r s : L4}

/-- Five of the eight contact locations of §40.2. The B color may be
the smooth bottom or the reflected actual first section. -/
structure FiveSites (B : α → Bool) (X : α → L4) (b : Bool) (o u r s : L4) : Prop where
  data : ∃ a d g l t : α, B a=b ∧ B d=b ∧ B g=b ∧ B l=b ∧
    X a=o ∧ X d=o+u+r ∧ X g=o+u+r+s ∧ X l=o+u+u+r+r+r+s ∧ X t=o+s ∧
    g≠a ∧ d≠l ∧ g≠l ∧ t≠g

namespace FiveSites
variable (C : FiveSites B X b o u r s)
include C

theorem ten (A : S.Team z i B N T X) (R : S.Outside z i)
    (hu : S.row i u=0)
    (h₁ : S.LowSite z i b (o+r))
    (hw : S.LowSite z i b (o+u-r-r-s)) : S.LowSite z i b (o+u) := by
  obtain ⟨a,d,g,l,t,ba,bd,bg,bl,ea,ed,eg,el,et,ga,dl,gl,tg⟩ := C.data
  have ho : S.sl i o=0 := ea ▸ (A.hit a).fit.1
  by_contra miss
  obtain ⟨n,H⟩ := missing_row (by rw [S.sl_add,ho,hu,sub_zero]) miss
  have ex (a c : α) (hb : B a=b) (hne : c≠a) (bound : n (o+u) ≤ n (X a)) :
      n (X c) < n (X a) := A.expose R (hb.symm ▸ H.le bound) hne
  have e₁ := H.site h₁
  have ew := H.site hw
  have e₂ := ex a g ba ga
  have e₃ := ex l d bl dl
  have e₄ := ex l g bl gl
  have e₅ := ex g l bg gl.symm
  have e₆ := ex g t bg tg
  have e₇ := ex d l bd dl.symm
  simp only [ea,ed,eg,el,et,map_add,map_sub]
    at e₁ ew e₂ e₃ e₄ e₅ e₆ e₇
  omega

end FiveSites

end Oda.Concrete.Smooth
