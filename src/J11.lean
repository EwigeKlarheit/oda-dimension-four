import J10

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Side
variable (A : S.Side z u p)
    (hd : ∀ i, 3 ≤ S.D z i) (hp : S.foreignRow z p) (hn : ¬ S.correction z)
include hd

include hp in
theorem four (ha : A.owes a) (hm : neg (S.D z) a = 4)
    (ht : 2*value (S.D z) u < A.loss) :
    5*A.loss ≤ 3*value (S.D z) u + 38*A.x := by
  have hh := A.weighted hd ha hm.ge;norm_num at hh
  unfold loss at ht ⊢
  rcases A.hy.eq_or_lt with h|h
  · linarith [A.hx]
  obtain ⟨b,hb⟩ := A.second h
  by_cases hn : 5 ≤ neg (S.D z) b
  · have := A.paid hd (b:=b) hb hn;norm_num at this;linarith
  have h₁ := (balance (S.D z) a).trans ha.1.cost
  have h₂ := hb.1.three hd hp
  rcases Tariff.neg_cases (a:=b) hd with h₃|⟨i,hi,hc⟩
  · omega
  have he : a i ≤ 0 := by
    by_contra! ht'
    have := (Tariff.small hd ht' (by omega)).2.1;omega
  have := A.extra hd ha hb hi he
  rw [hm] at this;norm_num at this;linarith [A.hx]

end Side

end Oda.Concrete.Smooth

