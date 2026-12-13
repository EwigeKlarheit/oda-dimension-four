import M231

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

def upper (a c:ℤ) := if 0≤c then max a c else max 0 (a+c)
def lower (a c:ℤ) := a+c-upper a c

theorem upper_lower (a c:ℤ):upper a c+lower a c=a+c:=by unfold lower;omega
theorem lower_le (a c:ℤ):lower a c≤upper a c:=by unfold lower upper;split <;> omega

theorem narrow_height (ha:0<a) (h:b*c-a*d=1) (he:upper a c=lower a c):
    a=1 ∧ (c=1 ∨ c= -1):=by
  have k:c=a ∨ c= -a:=by unfold lower upper at he;split at he <;>omega
  have j:a∣1:=by rw[←h];rcases k with rfl|rfl <;> simp [dvd_sub]
  have :=Int.isUnit_iff.mp (isUnit_of_dvd_one j)
  omega

omit [Fintype I] in
theorem Fence.two {Y F Y' F':ℤ} (h₁:Fence N P (k+1) Y F) (h₂:Fence N P (k+1) Y' F')
    (A:S.Team z i B N T X) (hk:0≤k) (he:F'=F-k*d) (hd:d≠0) (hy:Y≤Y'):Y≤k:=by
  by_contra! h
  have g:=h₁.middle A (by omega)
  have j:=h₂.middle A (by omega)
  rcases lt_or_gt_of_ne hd with e|e
  · have :=mul_le_mul_of_nonneg_left (show d≤-1 by omega) hk;omega
  have :=mul_le_mul_of_nonneg_left (show 1≤d by omega) hk;omega

omit [Fintype I] in
theorem Window.cap {Y F:ℤ} (H:Window N P a b c d k Y F)
    (A:S.Team z i B N T X) (ha:0<a) (hb:b≠0) (hd:d≠0) :Y+k*upper a c≤k:=by
  have hk:=H.k0
  unfold upper
  split
  next hc =>
    rcases le_total c a with he|he
    · rw[max_eq_left he]
      exact H.f₁.two H.f₃ A hk (d:=d) (by ring) hd (by linarith only[mul_nonneg hk hc])
    rw[max_eq_right he]
    exact H.f₂.two H.f₃ A hk (d:=b) (by ring) hb (by linarith only[mul_nonneg hk ha.le])
  next hc =>
    rcases le_total (a+c) 0 with he|he
    · rw[max_eq_left he,mul_zero,add_zero]
      exact H.f₀.two H.f₁ A hk rfl hb (by linarith only[mul_nonneg hk ha.le])
    rw[max_eq_right he]
    exact H.f₃.two H.f₁ A hk (d:=-d) (by ring) (neg_ne_zero.mpr hd)
      (by linarith only[mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_ge hc)])

end Oda.Concrete.Smooth

