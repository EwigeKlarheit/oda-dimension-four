import M193

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}

def drift (n:L4→+ℤ) (x y:L4) (F:Tone) := grade (asTone n) F (x,y)
def reachAt (n:L4→+ℤ) (t:ℤ) (x y:L4) (F:Tone) (h:ℝ) :=
  F x+(t+h-(n x:ℝ))*drift n x y F

theorem drift_eq : drift n x y F=(F y-F x)/((n y:ℝ)-n x):=rfl
theorem drift_neg : drift n x y (-F)= -drift n x y F:=by
  simp only [drift_eq,AddMonoidHom.neg_apply,←neg_sub',neg_div]

theorem reach_neg : reachAt n t x y (-F) r= -reachAt n t x y F r:=by
  rw[reachAt,reachAt,drift_neg,AddMonoidHom.neg_apply];ring

theorem reach_one : reachAt n t x y F 1=reachAt n t x y F 0+drift n x y F:=by
  unfold reachAt;ring

theorem reach_eq : reachAt n t x y F r=reachAt n t x y F 0+r*drift n x y F:=by
  unfold reachAt;ring

theorem reach_add : reachAt n t x y (F+G) r=reachAt n t x y F r+reachAt n t x y G r:=by
  simp only [reachAt,drift_eq,AddMonoidHom.add_apply]
  ring

theorem reach_smul : reachAt n t x y (s' • F) r=s'*reachAt n t x y F r:=by
  simp only [reachAt,drift_eq,AddMonoidHom.smul_apply,smul_eq_mul]
  ring

namespace March
variable (H:S.March z i ξ n t F x y)
include H
omit [Fintype I]

theorem wid : (0:ℝ)<(n y:ℝ)-n x:=sub_pos.mpr (Int.cast_lt.mpr (H.e.trans_lt H.f))

theorem increment (G:Tone):G y-G x=((n y:ℝ)-n x)*drift n x y G:=by
  rw[drift_eq,mul_div_cancel₀ _ H.wid.ne']

theorem seek (G:Tone) (h:ℝ):
    reachAt n t x y G h=G y-(n y-t-h:ℝ)*drift n x y G:=by
  unfold reachAt;linarith only [H.increment G]

theorem height (h:ℝ):reachAt n t x y (asTone n) h=t+h:=by
  simp only [reachAt,drift_eq,asTone_at,div_self H.wid.ne'];ring

theorem between (G:Tone) (hh:0≤r) (hr:r≤1):
    min (G x) (G y)≤reachAt n t x y G r ∧ reachAt n t x y G r≤max (G x) (G y):=by
  have h₀:0≤(t:ℝ)+r-n x:=by linarith only [hh,show (n x:ℝ)≤t by exact_mod_cast H.e]
  have h₁:0≤(n y:ℝ)-t-r:=by linarith only [hr,show (t:ℝ)+1≤n y by exact_mod_cast H.f]
  rcases le_total 0 (drift n x y G) with h|h
  · exact ⟨(min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg h₀ h)),
      by rw[H.seek];exact (sub_le_self _ (mul_nonneg h₁ h)).trans (le_max_right _ _)⟩
  exact ⟨by rw[H.seek];exact (min_le_right _ _).trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos h₁ h]),
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h₀ h)).trans (le_max_left _ _)⟩
end March

end Oda.Concrete.Smooth

