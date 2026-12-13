import J52

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M

open Label

theorem second_fee (hd : ∀ r, 3 ≤ S.D z r) :
    ∃ x, Site V 1 x ∧ S.sl i x=2 ∧ S.sl j x ≤ 1 ∧
      S.sl h x = bump S i h 2 ∧ S.sl h x + S.sl k x = S.bandFee i h k 2 ∧
      (S.bandFee i h k 2=1 → S.sl j x=0) ∧ S.narrowCost i v x := by
  by_cases h₁ : S.climb i (fun a => a=h ∨ a=k)
  · obtain ⟨x,hx,hi,hn,he⟩ := second_sample M.i0 h₁
    have hh := he _ M.ih.symm M.h0 (.inl rfl)
    have hk := he _ M.ik.symm M.k0 (.inr rfl)
    have hf : S.bandFee i h k 2=0 := by simp [bandFee,h₁]
    have := S.bump_fee i h k 2;have := bump_bound (S:=S) (t:=2) i h
    exact ⟨x,hx,hi,(hn j M.j0 M.ij.symm).1,by omega,by omega,by omega,hn⟩
  have hf : S.bandFee i h k 2=1 := by simp [bandFee,h₁]
  have hh : ∃ x, Site V 1 x ∧ S.sl i x = 2 ∧ S.narrowCost i v x ∧ S.sl h x = bump S i h 2 := by
    by_cases h₂ : S.climb i (fun a => a=h)
    · obtain ⟨x,hx,hi,hn,he⟩ := second_sample M.i0 h₂
      exact ⟨x,hx,hi,hn,by rw [he _ M.ih.symm M.h0 rfl];simp [bump,h₂]⟩
    obtain ⟨x,hx,hi,hn,_⟩ := second_sample M.i0 (S.reach hd _)
    have hl := bump_small (S:=S) hx hi h
    have hu := (hn h M.h0 M.ih.symm).1
    simp [bump,h₂] at hl ⊢
    exact ⟨x,hx,hi,hn,by omega⟩
  obtain ⟨x,hx,hi,hn,he⟩ := hh
  have hh := hn h M.h0 M.ih.symm
  have hk := hn k M.k0 M.ik.symm
  have ha := fee_le (S:=S) hx hi h k
  refine ⟨x,hx,hi,(hn j M.j0 M.ij.symm).1,he,?_,?_,hn⟩
  · by_cases hl : S.sl h x=0
    · omega
    have := hh.2 hl _ M.k0 M.ik.symm M.hk.symm;omega
  intro _
  by_cases hl : S.sl h x=0
  · exact hk.2 (by omega) _ M.j0 M.ij.symm M.jk
  exact hh.2 hl _ M.j0 M.ij.symm M.jh
end Board

end Oda.Concrete.Smooth

