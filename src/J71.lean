import J70

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
def freeLine (S : Smooth V I) (i j : I) (t r : ℤ) (h : I) :=
  ∃ p : R4, S.faceReal i j t r p ∧
    ∀ v : V, ∀ k, S.Board v i j h k → 0 < (bank S k).r p

namespace Combo
variable {P : Pad} {u s : ℤ} (C : S.Combo z i j t r u s P)
include C

omit C in
theorem int_of_cost (M : S.Board v i j h k) {p : R4} {m n : ℤ}
    (hp : S.faceReal i j t r p) (hh : (bank S h).r p=m) (hk : (bank S k).r p=n) :
    ∃ y : L4, p=embed y := by
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := M.site t r m n
  have aux (k : I) {c : ℤ} (he : (bank S k).r p=c) (ha : S.sl k x = c) :
      S.normal k (p-embed x)=0 := by
    rw [bank_real,← ha,sl,Int.cast_sub] at he
    rw [map_sub,normal,extend_at]
    unfold normal at he; linarith
  have hd : p-embed x ∈ Board.axis S i j :=
    (Board.mem_axis _ _ _ _).mpr ⟨aux i hp.1 h₁,aux j hp.2.1 h₂⟩
  refine ⟨x,sub_eq_zero.mp ?_⟩
  rw [M.coords hd,aux h hh h₃,aux k hk h₄];simp

theorem exposed (hn : ¬Split V z) (a : S.Corner i j)
    (ha : P.critical (mirror z ∘ S.slot i j u) (S.slot i j t)
      (mirror z (S.slot i j u (a,false)))) :
    S.freeLine i j t r a.val.1 := by
  obtain ⟨⟨p,hp,hp',he⟩,_⟩ := ha
  have ha' := C.N.body.mp hp'
  have hh : (bank S a.val.1).r p = ((S.D z a.val.1 - bump S i a.val.1 u:ℤ):ℝ) := by
    rw [mirror_r,slot_h,bank_real] at he
    simp only [map_sub,normal,extend_at] at he
    rw [bank_real,normal,D];push_cast;linarith
  refine ⟨p,ha',?_⟩
  intro w k M
  have hm := (M.swap.constraints t p ha'.2.2).1
  have hb := (bump_bound (S:=S) (t:=t) i k).1
  have hl : (0:ℝ) ≤ bump S i k t := by exact_mod_cast hb
  apply lt_of_le_of_ne (hl.trans hm)
  intro h
  obtain ⟨y,rfl⟩ := int_of_cost M ha' hh (show (bank S k).r p=((0:ℤ):ℝ) by simpa using h.symm)
  have helper {A : S.Corner i j × Bool → Row} (h : P.body A (embed y)) : P.holds A y := by
    refine ⟨h.1,fun a => ?_⟩
    have := h.2 a;rw [Row.at_int] at this;exact_mod_cast this
  exact hn (C.split (helper hp) (helper hp'))

end Combo

end Oda.Concrete.Smooth

