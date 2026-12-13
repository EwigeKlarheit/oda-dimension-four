import K47

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

structure Duet (S : Smooth V I) (z : L4) (i j : I) (t r u s : ℤ) (P : Pad) : Prop where
  N : S.Track i j t r P
  U : (S.plank i j u s).Nonempty
  hi : S.D z i=t+u
  hj : S.D z j=r+s
  hd : ∀ k, 3 ≤ S.D z k

namespace Duet
variable {P : Pad} {u s : ℤ} (C : S.Duet z i j t r u s P)
include C

omit [Fintype I] in
theorem plane {p : R4} : P.on p ↔
    (bank S i).r (embed z-p) = u ∧ (bank S j).r (embed z-p) = s := by
  rw [C.N.plane]
  have he (k : I) : (bank S k).r (embed z-p) = (S.D z k:ℝ) - (bank S k).r p := by
    simp only [bank_real,normal,map_sub,extend_at,D];push_cast;ring
  rw [he,he,C.hi,C.hj,Int.cast_add,Int.cast_add]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem body {p : R4} :
    P.body (mirror z ∘ S.rail i j u s) p ↔ S.Faced i j u s (embed z-p) := by
  simp only [Pad.body,C.plane,Function.comp_apply,mirror_r,Faced,and_assoc]

theorem holds :
    P.holds (mirror z ∘ S.rail i j u s) x ↔ z-x ∈ S.plank i j u s := by
  constructor
  · intro hx
    have h := C.body.mp (P.real_of_int _ hx)
    rw [← map_sub] at h
    obtain ⟨_,_,_,M⟩ := C.N.chart
    exact M.rail_actual C.U h
  intro hx
  have h := faceted hx
  rw [map_sub,← C.body] at h
  refine ⟨h.1,?_⟩
  intro a
  have := h.2 a;rw [Row.at_int] at this;exact_mod_cast this

theorem top_witness {p : R4} (hp : P.body (mirror z ∘ S.rail i j u s) p) (X : Row) :
    ∃ m, P.holds (mirror z ∘ S.rail i j u s) m ∧ X.r p ≤ (X.s m:ℝ) := by
  obtain ⟨_,_,_,M⟩ := C.N.chart
  obtain ⟨y,hy,hf⟩ := M.rail_top (C.body.mp hp) C.U (-extend X.n)
  refine ⟨z-y,C.holds.mpr (by rwa [sub_sub_cancel]),?_⟩
  rw [← X.at_int,map_sub]
  simp only [LinearMap.neg_apply,map_sub] at hf;unfold Row.r;rw [map_sub];linarith

end Duet

end Oda.Concrete.Smooth

