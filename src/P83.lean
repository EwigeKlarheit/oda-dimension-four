import P82

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}


namespace LastForty
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {a b c d : ℤ} {β : Bool}

namespace Diagonal
variable (F : Diagonal S i B X β o e r s H P Q a b c d)
variable (A : S.Team z i B N T X)
include A F

omit [Fintype I] in
theorem upper (lo : F.LowerPair) (hx : S.LowSite z i β x) (hk : 1≤F.zi x) :
    1≤F.ui x := by
  have aux (j : Fin 8) (hc : B (F.l j)=β) :
      F.diag (N (F.l j))*F.ui x + F.side (N (F.l j))*F.ti x + N (F.l j) s*F.zi x
        < N (F.l j) (X (F.l j)) - N (F.l j) o := by
    rw [←F.eval _ ((Zone.shelf hx).trans (F.origin A).symm)]
    exact sub_lt_sub_right ((A.clean _).site (hc.symm ▸ hx)) _
  have h₀ := F.strict A 4 0 (by decide)
  have hg := F.strict A 4 5 (by decide)
  have hh := F.strict A 4 6 (by decide)
  have ig := F.strict A 6 7 (by decide)
  have ih := F.strict A 6 4 (by decide)
  have ir := F.strict A 6 2 (by decide)
  have ne := aux 4 lo.1
  have nw := aux 6 lo.2
  simp only [F.p0,F.p2,F.p4,F.p5,F.p6,F.p7,map_add,map_zsmul]
    at h₀ hg hh ig ih ir ne nw
  simp only [zsmul_eq_mul,Int.cast_id] at hg hh ig ih ir nw
  by_contra! bad
  have hu : F.ui x≤0 := by omega
  rcases le_or_gt (F.ti x) 0 with ht|ht
  · have dg : F.diag (N (F.l 4))<0 := by unfold diag;linarith only [hg]
    have dh : F.side (N (F.l 4))<0 := by unfold side;linarith only [hh]
    linarith only [ne,mul_nonneg_of_nonpos_of_nonpos dg.le hu,
      mul_nonneg_of_nonpos_of_nonpos dh.le ht,
      le_mul_of_one_le_right (by linarith only [h₀] : 0≤N (F.l 4) s) hk]
  have dg : F.diag (N (F.l 6))<0 := by unfold diag;linarith only [ig]
  have dh : 0<F.side (N (F.l 6)) := by unfold side;linarith only [ih]
  have e : N (F.l 6) r= -c*F.diag (N (F.l 6))+a*F.side (N (F.l 6)) := by
    unfold diag side
    linear_combination -N (F.l 6) r * F.det.det
  have he : F.side (N (F.l 6)) ≤ N (F.l 6) r := by
    rw [e]
    exact le_add_of_nonneg_of_le (mul_nonneg_of_nonpos_of_nonpos
      (by have := F.det.C;omega) dg.le) (le_mul_of_one_le_left dh.le F.det.A)
  have hs : 0<N (F.l 6) s := by unfold side at he;linarith only [he,ir]
  have d₁ := mul_nonneg_of_nonpos_of_nonpos dg.le hu
  have d₂ := le_mul_of_one_le_right dh.le (show 1≤F.ti x by omega)
  unfold side at d₂ nw
  linarith only [d₁,d₂,nw,le_mul_of_one_le_right hs.le hk]

omit [Fintype I] in
theorem high (lo : F.LowerPair) (hx : S.LowSite z i β x) (hk : 0<F.zi x) :
    F.zi x≤F.xi x ∨ F.yi x≤F.zi x*(b+d-1) := by
  have p := F.upper A lo hx hk
  unfold ui at p
  by_contra! h
  linarith only [p,mul_le_mul_of_nonneg_left h.1.le (zero_le_one.trans F.det.D),
    mul_le_mul_of_nonneg_left h.2.le (zero_le_one.trans F.det.C),
    mul_le_mul_of_nonneg_right F.det.width.1 hk.le]

end Diagonal
end LastForty

end Oda.Concrete.Smooth
