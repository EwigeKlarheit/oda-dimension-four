import H46

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem margin {y : L4} {T : Finset I} (hy : A.Safe h T y)
    {i j : I} (hi : i ∈ T) (hj : ∀ d : L4, embed d ∈ W.vert U →
      (bank S j).n d = (bank S i).n d) :
    1 ≤ (bank S j).s y := by
  obtain ⟨x,hx,hx'⟩ := (A.constraints h i).choose_spec.2
  have hx₀ := hx.2 j
  have hx₁ := (W.deck_site U h A.x _).mp hx.1
  have hy₁ := (W.deck_site U h A.x _).mp hy.1
  have he := hj (x-y) (by simp [on_vert,at_vec,hx₁,hy₁])
  have ht := hy.2 i hi
  change -S.row j (x-y) = -S.row i (x-y) at he
  rw [map_sub,map_sub] at he
  rw [bank_int] at hx₀ ⊢;omega

theorem central {M : (B.pad h).Tip (bank S)} {k : I}
    (h₁ : S.normal k (embed M.d) ≤ S.normal k (embed M.e)) (h₂ : S.normal k (embed M.e) ≤ 0)
    (L : Walk M (-1)) {p : R4} (hp : W.fiber U (3/2) p) (hk : (bank S k).r p = 0) :
    (bank S k).r (L.route.atT (1/2)) = 0 := by
  obtain ⟨a,b,ha,hb,hr⟩ := summary M L _ h₁ h₂
  have hc : W.fiber U (3/2) (L.route.atT (1/2)) := by
    refine ⟨L.endpt,?_⟩
    have hh := ((B.body h).mp ((B.pad h).real_of_int _ M.hx)).2
    rw [Track.atT,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      hh.1,hh.2,at_vec,at_vec,L.route.wi,L.route.uj]
    norm_num;constructor <;> linarith
  let C : Crest M (-1) (S.normal k) := ⟨L,.inr rfl,a,b,ha,hb,hr,hc⟩
  have hmax : S.normal k p ≤ S.normal k (L.route.atT (1/2)) := C.max hp
  have hn := (bank_hull S).mpr L.endpt k
  rw [bank_real] at hk hn ⊢;linarith

end Over

end Oda.Concrete.Smooth.Walls

