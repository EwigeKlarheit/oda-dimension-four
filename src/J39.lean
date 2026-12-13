import J38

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


theorem match_pair (hd : ∀ j, 3 ≤ S.D z j) {x : L4} (hx : S.sl i x = 1 ∨ S.sl i x = 2)
    (hy : S.sl i (z-x) = 1 ∨ S.sl i (z-x) = 2) (hl : ∀ j ∈ T, 1 ≤ S.sl j x)
    (hr : ∀ j ∈ T, 1 ≤ S.sl j (z-x)) : Split V z := by
  have hw := L.width_low hm E hd hx hl
  have hw' := L.width_low hm E hd hy hr
  let t := max (bump S i p (S.sl i x) - S.sl p x) (bump S i q (S.sl i (z-x)) - S.sl q (z-x))
  let a := x + t • S.step v p
  obtain ⟨hi,ht⟩ := L.flat E.left E.lp
  have hz (j) (hj : S.row j (S.step v p)=0) : S.sl j a = S.sl j x := by
    unfold a;rw [S.sl_add,map_zsmul,hj,smul_zero,sub_zero]
  have hz' (j) (hj : S.row j (S.step v p)=0) : S.sl j (z-a) = S.sl j (z-x) := by
    rw [S.sl_sub,S.sl_sub,hz _ hj]
  have ha : S.sl p a = S.sl p x + t := by
    unfold a
    rw [S.sl_add,map_zsmul,zsmul_eq_mul,Int.cast_id,S.coeff_unit (extra_iff.mp E.lp).1];ring
  have hb : S.sl q a = S.sl q x - t := by
    unfold a
    rw [S.sl_add,map_zsmul,zsmul_eq_mul,Int.cast_id,L.across hm E.left E.lp E.right E.rq E.diff.symm]
    ring
  refine ⟨a,z-a,L.lift_point hm E hd (by rw [hz _ hi];exact hx)
      (fun j hj => by rw [hz _ (ht _ hj)];exact hl _ hj) ?_ ?_,
    L.lift_point hm E hd (by rw [hz' _ hi];exact hy)
      (fun j hj => by rw [hz' _ (ht _ hj)];exact hr _ hj) ?_ ?_,by abel⟩
  · rw [hz _ hi,ha];unfold t;omega
  · have := bump_bound (S:=S) (t:=S.sl i x) i q
    have := bump_bound (S:=S) (t:=S.sl i (z-x)) i q
    have := hd q
    rw [hz _ hi,hb];unfold t;have := S.sl_sub (z:=z) q x;omega
  · have := bump_bound (S:=S) (t:=S.sl i x) i p
    have := bump_bound (S:=S) (t:=S.sl i (z-x)) i p
    have := hd p
    rw [hz' _ hi,S.sl_sub p a,ha];unfold t;have := S.sl_sub (z:=z) p x;omega
  rw [hz' _ hi,S.sl_sub q a,hb];unfold t;have := S.sl_sub (z:=z) q x;omega

omit E in
theorem cardinal_three (hd : ∀ j, 3 ≤ S.D z j) : Split V z := by
  obtain ⟨v,w,p,q,E⟩ := L.both_ends hm
  obtain ⟨f,hf,he⟩ := L.allocate hd
  obtain ⟨x,hx,hx',_⟩ := L.realize E.left _ _ he
  have := L.small;have := hd i
  refine L.match_pair hm E hd (x:=x) (by omega) (.inr (by rw [S.sl_sub,hx];omega)) ?_ ?_
  · intro j hj;rw [hx' _ hj];exact (hf _ hj).1
  intro j hj;rw [S.sl_sub,hx' _ hj];have := hf _ hj;omega

end Label

end Oda.Concrete.Smooth

