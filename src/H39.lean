import H38

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (M : (A.pad h).Tip (bank S))

structure Crest (σ : ℤ) (f : R4 →ₗ[ℝ] ℝ) where
  walk : Walk M σ
  rate : σ = 1 ∨ σ = -1
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  repr : Represents W U f walk.route.i walk.route.j a b
  level : W.fiber U (3/2) (walk.route.atT (1/2))

variable (A h) in
theorem summit (f : R4 →ₗ[ℝ] ℝ) {σ : ℤ} (he : σ = 1 ∨ σ = -1)
    (hm : 2*m-σ = 3) :
    ∃ M : (A.pad h).Tip (bank S), Nonempty (Crest M σ f) ∧
      (A.pad h).site (M.x+M.d+M.e) ∧ ∀ j, 0 < (bank S j).s (M.x+M.d+M.e) := by
  obtain ⟨N,_,hN,h₁,h₂⟩ := lead A h f
  obtain ⟨L⟩ := go N he
  obtain ⟨a,b,ha,hb,hr⟩ := summary N L f h₁ h₂
  refine ⟨N,⟨⟨L,he,a,b,ha,hb,hr,L.endpt,?_⟩⟩,hN⟩
  have hh := ((A.body h).mp ((A.pad h).real_of_int _ N.hx)).2
  have hm' : (2:ℝ)*m-σ = 3 := by exact_mod_cast hm
  rw [Track.atT,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    hh.1,hh.2,at_vec,at_vec,L.route.wi,L.route.uj]
  constructor <;> linarith

namespace Crest
variable {M : (A.pad h).Tip (bank S)} {σ : ℤ} {f : R4 →ₗ[ℝ] ℝ}
    (C : Crest M σ f)

def q := C.walk.route.atT (1/2)
def i := C.walk.route.i
def j := C.walk.route.j

theorem eqn {p : R4} (hp : W.fiber U (3/2) p) :
    f C.q - f p = C.a * (bank S C.i).r p + C.b * (bank S C.j).r p := by
  have hq : W.fiber U (3/2) C.q := C.level
  have h : C.q - p ∈ W.vert U := by
    simp only [on_vert,map_sub,hq.2.1,hq.2.2,hp.2.1,hp.2.2,sub_self,and_self]
  have hi : (bank S C.i).r C.q = 0 := (C.walk.route.rows _).1
  have hj : (bank S C.j).r C.q = 0 := (C.walk.route.rows _).2
  rw [bank_real] at hi hj
  rw [← map_sub,C.repr _ h,map_sub,map_sub,bank_real,bank_real]
  rw [sub_eq_zero.mp hi,sub_eq_zero.mp hj]; rfl

theorem max {p : R4} (hp : W.fiber U (3/2) p) : f p ≤ f C.q := by
  have h := (bank_hull S).mpr hp.1
  rw [← sub_nonneg,C.eqn hp]
  exact add_nonneg (mul_nonneg C.ha (h _)) (mul_nonneg C.hb (h _))

end Crest

end Over

end Oda.Concrete.Smooth.Walls

