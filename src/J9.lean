import J8

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Side
variable (A : S.Side z u p)
    (hd : ∀ i, 3 ≤ S.D z i) (hp : S.foreignRow z p)

def owes (a : I → ℤ) := S.Trace z p a u 1 ∧ ∀ i, A.v i = u i + A.x*(a i:ℝ)
def pays (b : I → ℤ) := S.Trace z p b A.v 3 ∧ ∀ i, A.w i = A.v i + A.y*(b i:ℝ)

include hd
include A in
theorem nn : 0 ≤ value (S.D z) u := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (by exact_mod_cast (show 0 ≤ S.D z i by have := hd i;omega)) (A.hu i)

theorem weighted (ha : A.owes a) {n : ℤ} (h : n ≤ neg (S.D z) a) :
    (n:ℝ) * A.x ≤ value (S.D z) u := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h) A.hx).trans
    (Tariff.paid hd A.hu A.hv ha.2)

theorem paid (hb : A.pays b) {n : ℤ} (h : n ≤ neg (S.D z) b) :
    (n:ℝ) * A.y ≤ value (S.D z) u + A.x := by
  rw [mul_comm,←A.rate]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h) A.hy).trans
    (Tariff.paid hd A.hv A.hw hb.2)

theorem low : 3*A.x ≤ value (S.D z) u := by
  rcases A.hx.eq_or_lt with h|h
  · rw [←h,mul_zero];exact A.nn hd
  obtain ⟨a,ha⟩ := A.first h
  have := A.weighted hd (a:=a) ha (ha.1.one hd)
  norm_num at this;exact this

include hp in
theorem general : A.loss ≤ value (S.D z) u + 8*A.x := by
  have := A.nn hd
  unfold loss
  rcases A.hy.eq_or_lt with h|h
  · linarith [A.hx]
  obtain ⟨b,hb⟩ := A.second h
  have := A.paid hd (b:=b) hb (hb.1.three hd hp)
  norm_num at this;linarith

omit hd in
theorem unusual {i : I} (hx : 0 < A.x) (ha : A.owes a) (hi : a i < 0) (hn : a i ≠ -1)
    (hs : ∀ j, j ≠ i → 0 ≤ a j) : A.loss ≤ 7*A.x := by
  rcases A.hy.eq_or_lt with h|h
  · unfold loss;linarith
  obtain ⟨b,hb,_⟩ := A.second h
  exact (hn (ha.1.release hb A.hu hx ha.2 hi hs)).elim

end Side

end Oda.Concrete.Smooth

