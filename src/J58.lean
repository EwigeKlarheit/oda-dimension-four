import J57

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
def plank (S : Smooth V I) (i j : I) (t r : ℤ) :=
  {x : L4 | Site V 1 x ∧ S.sl i x=t ∧ S.sl j x=r}

def faceReal (S : Smooth V I) (i j : I) (t r : ℤ) (p : R4) :=
  (bank S i).r p=t ∧ (bank S j).r p=r ∧ ∀ a, 0 ≤ (S.slot i j t a).r p

omit [Fintype I] in
theorem plank_fin (S : Smooth V I) (i j : I) (t r : ℤ) :
    (S.plank i j t r).Finite :=
  (finitely_many V).subset (fun _ hx => one_site.mp hx.1)

omit [Fintype I] in
theorem plank_real (hx : x ∈ S.plank i j t r) : S.faceReal i j t r (embed x) := by
  obtain ⟨hs,hi,hj⟩ := hx
  refine ⟨?_,?_,fun a => ?_⟩
  · rw [Row.at_int,bank_int];exact congrArg (Int.cast : ℤ → ℝ) hi
  · rw [Row.at_int,bank_int];exact congrArg (Int.cast : ℤ → ℝ) hj
  rw [Row.at_int];exact_mod_cast slot_bound hs hi a

structure Terrace (S : Smooth V I) (i j : I) (t r : ℤ) : Prop where
  ht : t=1 ∨ t=2
  rich : ∀ (v : V) h k, S.Board v i j h k →
    ∃ x ∈ S.plank i j t r, S.sl h x = bump S i h t ∧
      S.sl h x + S.sl k x = S.bandFee i h k t
  fan : ∀ f : R4 →ₗ[ℝ] ℝ, ∃ (v : V) (h k : I),
    S.Board v i j h k ∧ f (embed (S.step v h)) ≤ 0 ∧ f (embed (S.step v k)) ≤ 0

theorem Twin.terrace (T : S.Twin z i j l b) (ht : t=1 ∨ t=2)
    (ha : t-1 ≤ r) (hb : r ≤ 1+b*t-(t-1)) : S.Terrace i j t r := by
  refine ⟨ht,?_,T.summit⟩
  intro v h k M
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := T.choice M ht ha hb
  exact ⟨x,⟨hx,hi,hj⟩,hh,hk⟩

namespace Terrace
variable (N : S.Terrace i j t r)
include N

theorem top {p : R4} (hp : S.faceReal i j t r p) (f : R4 →ₗ[ℝ] ℝ) :
    ∃ x ∈ S.plank i j t r, f p ≤ f (embed x) := by
  obtain ⟨v,a,c,M,h₁,h₂⟩ := N.fan f
  have upper {h k} (Q : S.Board v i j h k)
      (hf : f (embed (S.step v h)) ≤ f (embed (S.step v k)))
      (hf' : f (embed (S.step v k)) ≤ 0) :
      ∃ x ∈ S.plank i j t r, f p ≤ f (embed x) := by
    obtain ⟨x,hx,hh,hk⟩ := N.rich _ _ _ Q
    refine ⟨x,hx,Q.maximal f ?_ ?_ hp.2.2 hh hk hf hf'⟩
    · rw [hx.2.1,hp.1]
    rw [hx.2.2,hp.2.1]
  rcases le_total (f (embed (S.step v a))) (f (embed (S.step v c))) with hh|hh
  · exact upper M hh h₂
  exact upper M.swap hh h₁

end Terrace

end Oda.Concrete.Smooth

