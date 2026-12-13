import H18

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar
open OdaXII Oda.Assembly
variable {I : Type*}

namespace Pad
variable (P : Pad) (B : I → Row)
theorem endpoint (hg : P.regular B) {x y : L4} {r : R4} (hx : P.holds B x)
    (hy : P.holds B y) (i k : I) (hi : (B i).s x = 0) (hi' : (B i).s y = 0)
    (hk : (B k).s x = 0) (hk' : 0 < (B k).s y)
    (hr : r ∈ P.axis) (hr' : extend (B i).n r ≠ 0) :
    ∃ e, Nonempty (P.Mount B i e) ∧ embed y-embed x = ((B k).s y:ℝ) • embed e := by
  have h := hg _ (P.real_of_int B hx) i k (by rw [Row.at_int,hi,Int.cast_zero])
    (by rw [Row.at_int,hk,Int.cast_zero]) _ hr hr' _ (P.diff hy.1 hx.1)
    (by rw [Row.diff_real,Row.at_int,Row.at_int,hi,hi',sub_self])
    (by rw [Row.diff_real,Row.at_int,Row.at_int,hk,Int.cast_zero,sub_zero];exact_mod_cast hk'.ne')
  obtain ⟨e,he,he₀,he₁⟩ := h 0 1
  obtain ⟨d,hd,hd₁,hd₀⟩ := h 1 0
  have hk'' : (1:ℝ) ≤ (B k).s y := by exact_mod_cast (show 1 ≤ (B k).s y by omega)
  have heq : embed y-embed x = ((B k).s y:ℝ) • embed e := by
    apply sub_eq_zero.mp
    refine P.lock B i k hr he (P.axis.sub_mem (P.diff hy.1 hx.1) (P.axis.smul_mem _ he))
      hr' (by simp [extend_at,he₀]) (by simp [extend_at,he₁]) ?_ ?_
    · rw [map_sub,Row.diff_real];simp [Row.at_int,hi,hi',extend_at,he₀]
    rw [map_sub,Row.diff_real];simp [Row.at_int,hk,extend_at,he₁]
  refine ⟨e,⟨⟨k,x,d,hx,?_,hi,hk,hd,he₀,hd₁,he₁,hd₀⟩⟩,heq⟩
  refine P.edge B hx hy (inv_nonneg.mpr (by linarith : (0:ℝ) ≤ (B k).s y))
    (inv_le_one_of_one_le₀ hk'') ?_
  rw [map_sub,heq,inv_smul_smul₀ (by linarith)]

end Pad

end Oda.Concrete.Planar

