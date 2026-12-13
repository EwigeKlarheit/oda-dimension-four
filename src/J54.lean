import J53

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

include M
theorem at_end (ht : t=1 ∨ t=2) :
    ∃ x, Site V 1 x ∧ S.sl i x=t ∧ S.sl j x ≤ t-1 ∧
      S.sl h x = bump S i h t ∧ S.sl h x + S.sl k x = S.bandFee i h k t ∧
      (S.bandFee i h k t=1 → S.sl j x=0) := by
  rcases ht with rfl|rfl
  · refine ⟨S.firstSite v i,S.unit_site v i,S.first_main M.i0,?_⟩
    simp [S.first_kept M.j0 M.ij.symm,S.first_kept M.h0 M.ih.symm,
      S.first_kept M.k0 M.ik.symm,S.fee_one,bump]
  obtain ⟨x,hx,hi,hj,hh,hk,he,_⟩ := M.second_fee T.hd
  exact ⟨x,hx,hi,hj,hh,hk,he⟩

theorem choice (ht : t=1 ∨ t=2) (ha : t-1 ≤ r) (hb : r ≤ 1+b*t-(t-1)) :
    ∃ x, Site V 1 x ∧ S.sl i x=t ∧ S.sl j x=r ∧
      S.sl h x = bump S i h t ∧ S.sl h x + S.sl k x = S.bandFee i h k t := by
  obtain ⟨w,N⟩ := T.across M
  obtain ⟨x,hx,hi,hj,hh,hk,_⟩ := T.at_end M ht
  obtain ⟨y,hy,hi',hl,hh',hk',_⟩ := T.flip.at_end N ht
  have hc := T.add y; rw [hi'] at hc
  obtain ⟨d,hd,hd₁,hd₂,hd₃,hd₄⟩ := M.nearby hx hy (hi.trans hi'.symm)
    (hh.trans hh'.symm) (by omega) (hj.trans ha) (by omega)
  exact ⟨d,hd,hd₁.trans hi,hd₂,hd₃.trans hh,by omega⟩

theorem choice_switched (ht : t=1 ∨ t=2) (ha : t-1 ≤ r) (hb : r ≤ 1+b*t-(t-1)) :
    ∃ x, Site V 1 x ∧ S.sl i x=t ∧ S.sl j x=r ∧
      S.sl k x = bump S i k t ∧ S.sl h x + S.sl k x = S.bandFee i h k t := by
  obtain ⟨x,hx,hi,hj,hk,he⟩ := T.choice M.swap ht ha hb
  rw [S.fee_sym] at he
  exact ⟨x,hx,hi,hj,hk,by omega⟩

end Twin

end Oda.Concrete.Smooth

