import J35

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L

variable {v w : V} {p q : I} (hm : T.card=3) (E : Ends S i T v w p q)
include hm E


theorem price_zero {u : V} (hu : S.level i u = 0) {j} (hj : j ∈ extra S i T u) :
    S.speed u (S.row p+S.row q) j = 0 := by
  rw [speed,AddMonoidHom.add_apply]
  have hh := S.coeff_unit (extra_iff.mp hj).1
  rcases L.cover_ends hm E hu hj with h|h
  · subst j;rw [hh,L.across hm hu hj E.right E.rq E.diff.symm];omega
  subst j;rw [hh,L.across hm hu hj E.left E.lp E.diff];omega

theorem charge {u : V} (hu : S.level i u = 0)
    (ht : ∀ j, j ≠ i → 0 ≤ S.speed u (S.row p+S.row q) j)
    (x y : L4) (hh : S.speed u (S.row p+S.row q) i * S.sl i y ≤
                  S.speed u (S.row p+S.row q) i * S.sl i x)
    (h : ∀ j ∈ T, S.level j u = 0 → S.sl j y ≤ S.sl j x) :
    S.sl p y + S.sl q y ≤ S.sl p x + S.sl q x := by
  let f := S.row p + S.row q
  suffices S.deficit u f y ≤ S.deficit u f x by
    rw [S.deficit_eq,S.deficit_eq] at this
    simp only [f,AddMonoidHom.add_apply] at this;unfold sl;omega
  apply Finset.sum_le_sum; intro j _
  by_cases hi : j=i
  · subst j;exact hh
  by_cases hl : S.level j u = 0
  · by_cases hj : j ∈ T
    · exact mul_le_mul_of_nonneg_left (h _ hj hl) (ht _ hi)
    have he : S.speed u f j = 0 := L.price_zero hm E hu (extra_iff.mpr ⟨hl,hi,hj⟩)
    rw [he,zero_mul,zero_mul]
  have he := not_not.mp (mt (S.live u f j) (mt (S.level_zero _ _).mpr hl))
  rw [he,zero_mul,zero_mul]

theorem width_one {x : L4} (hx : S.sl i x = 1) (hl : ∀ j ∈ T, 1 ≤ S.sl j x) :
    0 ≤ S.sl p x + S.sl q x := by
  obtain ⟨u,hu,ht⟩ := S.base_top i (S.row p+S.row q)
  let y := u.val + S.step u i
  have hy := (S.sl_iff _).mp (S.unit_site u i)
  apply le_trans (add_nonneg (hy p) (hy q))
  refine L.charge hm E hu ht x y ?_ ?_
  · rw [hx,show S.sl i y=1 by
      unfold y;rw [S.sl_add,S.coeff_unit hu,show S.sl i u = 0 from hu];omega]
  intro j hj hh
  have hn : j ≠ i := by rintro rfl;exact L.omitRow hj
  unfold y;rw [S.sl_add,S.coeff_zero hh hn,show S.sl j u =0 from hh]
  have := hl _ hj;omega

end Label

end Oda.Concrete.Smooth

