import H47

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem displaced {T : Finset I} {y : L4} (hy : A.Safe h T y)
    {M : (B.pad h).Tip (bank S)} (hi : M.i ∈ T) (hj : M.j ∈ T)
    (Q : Chosen M (-1)) (k : I) :
    (bank S k).s y = (bank S k).s M.x + (bank S k).n Q.route.m +
      (bank S Q.route.i).s y * (bank S k).n M.d +
      (bank S Q.route.j).s y * (bank S k).n M.e ∧
    1 ≤ (bank S Q.route.i).s y ∧ 1 ≤ (bank S Q.route.j).s y := by
  have hu : Kind M 1 0 M.i := ⟨M.tight,M.di,M.ei⟩
  have hv : Kind M 0 1 M.j := ⟨M.join,M.dj,M.ej⟩
  refine ⟨?_,margin A h hy hi (fun _ d => compare M Q.left hu d),
    margin A h hy hj (fun _ d => compare M Q.right hv d)⟩
  let w := y - (M.x+Q.route.m)
  have hw : embed w ∈ W.vert U := by
    have hm := (W.deck_site U h B.x _).mp M.hx.1
    have ht := (W.deck_site U h A.x _).mp hy.1
    rw [on_vert,at_vec,at_vec];simp only [w,map_sub,map_add,hm.1,hm.2,ht.1,ht.2,A.first,A.second,B.first,B.second,Q.route.wi,Q.route.uj]
    norm_cast;omega
  have eq (i : I) : (bank S i).n w =
      (bank S i).s y - (bank S i).s M.x - (bank S i).n Q.route.m := by
    unfold w;rw [map_sub,map_add,Row.s,Row.s];ring
  have hp := slope M (k:=k) hw
  rw [compare M hu Q.left hw,compare M hv Q.right hw,eq,eq,eq,Q.route.hi,Q.route.hj,Q.route.i0,Q.route.j0] at hp
  simp only [sub_zero] at hp;omega

theorem half_cost {M : (B.pad h).Tip (bank S)} (L : Walk M (-1)) {k : I}
    (hk : (bank S k).r (L.route.atT (1/2)) = 0) :
    (bank S k).n L.base.route.m =
      -2 * (bank S k).s M.x - L.cost * (bank S k).n M.e := by
  rw [Track.real_at] at hk
  have he : (bank S k).n L.route.m = -2 * (bank S k).s M.x := by
    exact_mod_cast (show ((bank S k).n L.route.m:ℝ) = -2 * ((bank S k).s M.x:ℝ) by linarith)
  rw [L.turn,map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] at he;omega

end Over

end Oda.Concrete.Smooth.Walls

