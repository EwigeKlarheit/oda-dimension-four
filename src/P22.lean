import P21

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

def zoneSites (S : Smooth V I) (z : L4) (i : I) (β : Bool) : Set L4 :=
  {x | S.LowSite z i β x}

omit [Fintype I] in
theorem zoneSites_finite (one : S.D z i=1) (β : Bool) : (S.zoneSites z i β).Finite := by
  apply ((S.finite_deck i (if β then 1 else 0)).image (LowChart.back z β)).subset
  exact fun x hx => ⟨_,(LowChart.zone_layer one β x).mp hx,LowChart.back_back _ _ _⟩

namespace Team
variable (A : S.Team z i B N T X) (R : S.Outside z i)
include A R

theorem tone_strict (h : ∀ y∈S.zoneSites z i (B a), F y<F (X a)) :
    F (X b) ≤ F (X a) := by
  by_contra! hg
  let D := insert (X b-X a) ((fun y=>X a-y) '' S.zoneSites z i (B a))
  have hd : D.Finite := ((zoneSites_finite R.one (B a)).image _).insert _
  obtain ⟨n,hn⟩ := Tests39.strict (F:=F) hd (by
    rintro y (rfl|⟨y,hy,rfl⟩)
    · rw [map_sub];exact sub_pos.mpr hg
    rw [map_sub];exact sub_pos.mpr (h y hy))
  have he : S.Legal z i (B a) n (n (X a)) := by
    intro p hp
    obtain ⟨x,hx,hq⟩ := R.crown hp n
    have h₁ := hn (X a-x) (.inr ⟨x,hx,rfl⟩)
    rw [map_sub] at h₁
    exact hq.trans_lt (Int.cast_lt.mpr (sub_pos.mp h₁))
  have h₂ := hn _ (.inl rfl)
  rw [map_sub] at h₂
  exact (A.expose R he (by rintro rfl;exact hg.false)).not_ge (sub_pos.mp h₂).le

/-- Real objectives obey strict contact domination. -/
theorem tone_reach (gt : F (X a)<F (X b)) (hx : Summit (S.zoneSites z i (B a)) F x) :
    F (X a)<F x := by
  by_contra! hn
  let m := max 0 ((asTone (N a) (X a) - asTone (N a) (X b)) / (F (X b)-F (X a))) + 1
  have hm : 0≤m := by unfold m; exact add_nonneg (le_max_left _ _) zero_le_one
  have hw : asTone (N a) (X a) - asTone (N a) (X b) < m*(F (X b)-F (X a)) :=
    (div_lt_iff₀ (sub_pos.mpr gt)).mp ((le_max_right _ _).trans_lt (lt_add_one _))
  apply (A.tone_strict R (a:=a) (b:=b) (F:=tip (asTone (N a)) F m) ?_).not_gt
  · rw [tip_at,tip_at];linarith only [hw]
  intro y hy
  rw [tip_at,tip_at]
  exact add_lt_add_of_lt_of_le (Int.cast_lt.mpr ((A.clean a).site hy))
    (mul_le_mul_of_nonneg_left ((hx.2 y hy).trans hn) hm)

end Team

end Oda.Concrete.Smooth
