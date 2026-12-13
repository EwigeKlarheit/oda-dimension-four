import J63

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
structure Combo (S : Smooth V I) (z : L4) (i j : I) (t r u s : ℤ) (P : Pad) : Prop where
  N : S.Slice i j t r P
  U : S.Terrace i j u s
  hi : S.D z i=t+u
  hj : S.D z j=r+s
  hd : ∀ k, 3 ≤ S.D z k

namespace Combo
variable {P : Pad} {u s : ℤ} (C : S.Combo z i j t r u s P)
include C

omit [Fintype I] in
theorem plane {p : R4} : P.on p ↔
    (bank S i).r (embed z-p) = u ∧ (bank S j).r (embed z-p) = s := by
  rw [C.N.plane]
  have he (k : I) : (bank S k).r (embed z-p) = (S.D z k:ℝ) - (bank S k).r p := by
    simp only [bank_real,normal,map_sub,extend_at,D];push_cast;ring
  rw [he,he,C.hi,C.hj,Int.cast_add,Int.cast_add]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

omit [Fintype I] in
theorem body {p : R4} :
    P.body (mirror z ∘ S.slot i j u) p ↔ S.faceReal i j u s (embed z-p) := by
  simp only [Pad.body,C.plane,Function.comp_apply,mirror_r,faceReal,and_assoc]

theorem holds :
    P.holds (mirror z ∘ S.slot i j u) x ↔ z-x ∈ S.plank i j u s := by
  constructor
  · intro hx
    have h := C.body.mp (P.real_of_int _ hx)
    rw [← map_sub] at h
    exact C.U.actual h
  intro hx
  have h := plank_real hx
  rw [map_sub,← C.body] at h
  refine ⟨h.1,?_⟩
  intro a
  have := h.2 a;rw [Row.at_int] at this;exact_mod_cast this

theorem top_witness {p : R4} (hp : P.body (mirror z ∘ S.slot i j u) p) (X : Row) :
    ∃ m, P.holds (mirror z ∘ S.slot i j u) m ∧ X.r p ≤ (X.s m:ℝ) := by
  obtain ⟨y,hy,hf⟩ := C.U.top (C.body.mp hp) (-extend X.n)
  refine ⟨z-y,C.holds.mpr (by rwa [sub_sub_cancel]),?_⟩
  rw [← X.at_int,map_sub]
  simp only [LinearMap.neg_apply,map_sub] at hf;unfold Row.r;rw [map_sub];linarith

end Combo

end Oda.Concrete.Smooth

