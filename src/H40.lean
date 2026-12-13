import H39

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (M : (A.pad h).Tip (bank S))

namespace Crest
variable {M : (A.pad h).Tip (bank S)} {σ : ℤ} {f : R4 →ₗ[ℝ] ℝ}
    (C : Crest M σ f)

theorem bonus (k : I) (hk : (bank S k).s M.x = 0) :
    (bank S k).s (M.x+M.d+M.e) ≤ 2 := by
  rw [Row.add,Row.add,hk]
  rcases live_shape M k hk with h|h|h <;> omega

theorem transfer {n : ℤ} {B : W.Over U n} {N : (B.pad h).Tip (bank S)}
    {τ : ℤ} (D : Crest N τ f) :
    C.a * ((bank S C.i).s N.x:ℝ) + C.b * ((bank S C.j).s N.x:ℝ) ≤ C.a+C.b := by
  have hd : W.fiber U (3/2) D.q := D.level
  have he := C.eqn hd
  have hi : f C.q ≤ f D.q := D.max C.level
  have hp := (bank_hull S).mpr hd.1
  have upper (k) (r : ℝ) (hr : 0 ≤ r) (hk : r*(bank S k).r D.q ≤ 0) :
      r * ((bank S k).s N.x:ℝ) ≤ r := by
    rcases hr.eq_or_lt with hr'|hr'
    · rw [← hr',zero_mul]
    have hx := D.walk.route.start D.rate D.walk.endpt (k:=k)
      ((nonpos_of_mul_nonpos_right hk hr').antisymm (hp _))
    exact mul_le_of_le_one_right hr (by exact_mod_cast hx)
  have n₁ := mul_nonneg C.ha (hp C.i)
  have n₂ := mul_nonneg C.hb (hp C.j)
  exact add_le_add (upper _ C.a C.ha (by linarith)) (upper _ C.b C.hb (by linarith))

include C in
theorem enough (hd : ∀ i, 3 ≤ S.D z i)
    {n : ℤ} {B : W.Over U n} {N : (B.pad h).Tip (bank S)}
    {τ : ℤ} (D : Crest N τ f) (h₀ : m+n = 3) :
    f (embed z) ≤ f (embed (M.x+M.d+M.e)) + f (embed N.x) := by
  let x := M.x+M.d+M.e
  have hb (k) (hk : (bank S k).s M.x = 0) :
      S.normal k (embed x+embed N.x-embed z) ≥ 1 - ((bank S k).s N.x:ℝ) := by
    have h : S.row k x + S.row k N.x - S.row k z ≥ 1-(bank S k).s N.x := by
      have hi : (bank S k).s x ≤ 2 := bonus k hk
      rw [bank_int] at hi ⊢
      have := hd k;unfold Smooth.D at this;omega
    rw [normal,map_sub,map_add,extend_at,extend_at,extend_at];exact_mod_cast h
  have hh₁ := ((A.body h).mp ((A.pad h).real_of_int _ M.hx)).2
  have hh₂ := ((B.body h).mp ((B.pad h).real_of_int _ N.hx)).2
  have hv : embed x + embed N.x - embed z ∈ W.vert U := by
    have hw : (2:ℝ)*S.height W.a-W.p z = 3 := by exact_mod_cast W.da
    have hu : (2:ℝ)*S.height U.a-U.p z = 3 := by exact_mod_cast U.da
    have hm : (m:ℝ)+n=3 := by exact_mod_cast h₀
    have hd' := (W.on_vert U _).mp (upright M)
    have he' := (W.on_vert U _).mp (lateral M)
    simp only [on_vert,x,map_sub,map_add,hh₁,hh₂,hd',he']
    rw [W.at_vec z,U.at_vec z]
    constructor <;> linarith
  have hi := mul_le_mul_of_nonneg_left (hb C.i C.walk.route.hi) C.ha
  have hj := mul_le_mul_of_nonneg_left (hb C.j C.walk.route.hj) C.hb
  change f (embed z) ≤ f (embed x) + f (embed N.x)
  rw [← map_add,← sub_nonneg,← map_sub,C.repr _ hv]
  unfold i at hi
  unfold j at hj
  have ht := C.transfer D
  unfold i j at ht
  linarith

end Crest

end Over

end Oda.Concrete.Smooth.Walls

