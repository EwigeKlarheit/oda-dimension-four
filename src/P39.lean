import P38

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Grid
variable (F : Grid S i B X β o e r s H P Q a b c d)

omit [Fintype I] in
theorem w_value (hw : F.W x) : F.ji x < 0 := by
  obtain ⟨hz,hx,hy⟩ := hw
  have hd := F.hd
  have hc := F.hc
  unfold ji ui
  rw [hz,mul_zero,add_zero]
  exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by omega) hx).trans_lt
    (mul_pos (by omega) (by omega)))

omit [Fintype I] in
theorem d_value (hw : F.D x) : d ≤ F.ji x := by
  obtain ⟨hz,hx,hy⟩ := hw
  have hd := F.hd
  have hc := F.hc
  have hb := F.hb
  have he : d-1≤c*(b+d-1) := by
    have h := le_mul_of_one_le_left (by omega:0≤b+d-1) hc
    omega
  unfold ji ui
  linarith only [le_mul_of_one_le_right (by omega:0≤d) hx,
    mul_le_mul_of_nonpos_right he hz,mul_le_mul_of_nonneg_left hy (by omega:0≤c)]

variable (A : S.Team z i B N T X)
include A F
variable [Fintype α] (R : S.Outside z i)
include R

/-- A flexible variant of §39.1. Split the level-zero sites precisely
at τ: the low group goes with W, the high group with D. -/
theorem force (W : F.Band z) {τ : ℤ} (hτ : 0≤τ)
    (down : ∀ x, S.LowSite z i β x → F.zi x<0 → τ≤F.ji x) : F.Reach z τ := by
  by_contra h
  let D' := fun x=>F.zi x≤0 ∧ τ≤F.ji x
  have hc := F.other A R 1 (by decide)
  have height : H (X (F.l 1))=H o := by rw [F.p1,map_add,F.axes.ne,add_zero]
  have height' (l) : H (X (F.l 1))≤H (X l) := by
    have e := (F.rise A R).1 l
    omega
  have subset (x) (hx : S.LowSite z i β x) (hd : D' x) : F.D x :=
    (W x hx hd.1).resolve_left (fun hw=>(F.w_value hw).not_ge (hτ.trans hd.2))
  have pos (x) (hx : S.LowSite z i β x) (he : ¬D' x) :
      0≤F.zi x ∧ F.ji x≤τ := by
    refine ⟨le_of_not_gt (fun l=> he ⟨l.le,down _ hx l⟩),?_⟩
    rcases le_or_gt (F.zi x) 0 with l|l
    · exact (lt_of_not_ge (fun ge=>he ⟨l,ge⟩)).le
    exact le_of_not_gt (fun lt=>h ⟨x,hx,by omega,lt⟩)
  have gate : Tests39.Gate S z i (B (F.l 1)) H F.cost (X (F.l 1)) (F.cost o+τ) D' := by
    rw [hc]
    constructor
    · intro x hx ha
      have hk : 1≤F.zi x := by unfold zi;omega
      have hv : d≤F.ji x := by
        unfold ji
        have := F.upper A R hx hk
        have := le_mul_of_one_le_right (sub_nonneg.mpr F.hd) hk
        omega
      rw [← F.cost_eq] at hv
      have := F.cost_one
      omega
    · exact F.low A R
    · obtain ⟨x,hx,hg⟩ := F.above A R (!β)
      exact ⟨x,hx,by omega⟩
    · rw [Bool.not_not]
      obtain ⟨x,hx,hg⟩ := F.below A R
      exact ⟨x,hx,hg.le,down _ hx hg⟩
    · rw [Bool.not_not]
      obtain ⟨x,hx,hw⟩ := F.west_site A R W
      exact ⟨x,hx,fun hd=>(F.w_value hw).not_ge (hτ.trans hd.2)⟩
    · intro y _ hy
      obtain ⟨h₁,h₂⟩ := hy
      unfold zi at h₁
      rw [←F.cost_eq] at h₂
      constructor <;> omega
    · rw [Bool.not_not]
      intro y hy he
      obtain ⟨h₁,h₂⟩ := pos _ hy he
      unfold zi at h₁
      rw [←F.cost_eq] at h₂
      constructor <;> omega
    rw [Bool.not_not]
    intro y _ dy x hx dx
    have hn := (pos _ hx dx).1
    obtain ⟨hy,hg⟩ := dy
    by_cases h : H y<H x
    · exact .inl h
    have le : F.zi x≤0 := by unfold zi at hy ⊢;omega
    have lt : F.ji x<τ := lt_of_not_ge (fun ge=>dx ⟨le,ge⟩)
    rw [←F.cost_eq] at hg lt
    right;omega
  apply Tests39.no_gate A R gate _ height'
  intro G loud y hy hd
  rw [hc,Bool.not_not] at hy
  exact F.away A R W loud hy (subset _ hy.1 hd)

end Grid
end LastForty

end Oda.Concrete.Smooth
