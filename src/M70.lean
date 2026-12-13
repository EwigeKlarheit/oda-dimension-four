import M69

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

namespace Team
variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
include A R

omit A in
theorem reaches_of_site_bound (hn:∀x:L4,S.Zone z i c (embed x)→n x≤n y) :
    S.Reaches z i c n y:=by
  intro p hp
  obtain ⟨x,hx,e⟩:=R.crown hp n;exact e.trans (Int.cast_le.mpr (hn _ hx))

theorem level_reach (hne:b≠a) (e:n (X a)≤n (X b)) :
    ∃x:L4,S.Zone z i (B a) (embed x) ∧ n (X a)≤n x:=by
  by_contra! h
  apply e.not_gt
  apply A.expose R _ hne
  intro p hp
  obtain ⟨x,hx,he⟩:=R.crown hp n
  exact he.trans_lt (Int.cast_lt.mpr (h _ hx))

theorem strict_reach (hne:b≠a) (e:n (X a)=n (X b)) (hc:B b=B a) (hn:S.ActiveRow i n):
    ∃x:L4,S.Zone z i (B a) (embed x) ∧ n (X a)<n x:=by
  by_contra! h
  refine A.no_common R (reaches_of_site_bound R h) ?_ hne.symm hc hn
  rw[hc]
  exact reaches_of_site_bound R (by rw[←e];exact h)

end Team

theorem integer_round (x m:ℤ) (hm:0<m):
    ∃u r:ℤ,0≤r ∧ r<m ∧ m*u=x+r:=by
  exact ⟨-(-x/m),-x%m,Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm,
    by rw [mul_neg];have := Int.emod_add_mul_ediv (-x) m;omega⟩

theorem segment_le {a m r:ℤ} (hr:0≤r) (h:r≤m) :
    r*a≤m*max 0 a:=by
  rcases le_total a 0 with e|e
  · rw [max_eq_left e,mul_zero];exact mul_nonpos_of_nonneg_of_nonpos hr e
  rw [max_eq_right e];exact mul_le_mul_of_nonneg_right h e

end Oda.Concrete.Smooth

