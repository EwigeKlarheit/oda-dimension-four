import P55

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

variable {u y' : V}

structure Drop (S : Smooth V I) (i j g h k : I) (v u y' : V) (w : L4)
    (H : L4 →+ ℤ) (c d : ℤ) : Prop where
  tri : S.Triangle v u y' i j g h k 1 c d
  wi : S.sl i w=1
  zero : S.sl j w=0 ∧ S.sl h w=0 ∧ S.sl k w=0
  big : 1<c
  neg : c*H (S.step v j)+H (S.step v h)<0

theorem pick (T : S.Triangle v u y' i j g h k 1 c d)
    (hj : H (S.step v j)≤H (S.step v h)) (hk : H (S.step v j)≤H (S.step v k))
    (hw : S.sl i w=1)
    (hz : ∀ l, S.level l v=0 → i≠l → S.sl l w=0)
    (hf : c*H (S.step v j)+H (S.step v h)<0)
    (ha : ∃x∈S.deck i 1,H x<H w)
    {l : I} (hl : S.level l v=0) (ne : i≠l)
    (charge : ∀ x∈S.deck i 1, H x<H w → 1<S.sl l x) :
    j=l ∧ Drop S i j g h k v u y' w H c d := by
  have B := T.base
  obtain ⟨a,hai,ha'⟩ := ha
  have ev (x) (hx : x∈S.deck i 1) :
      H x-H w=S.sl j x*H (S.step v j)+S.sl h x*H (S.step v h)+S.sl k x*H (S.step v k) := by
    have e := B.loss H x
    have f := B.loss H w
    rw [hz _ B.j0 B.ij,hz _ B.h0 B.ih,hz _ B.k0 B.ik,hw] at f
    rw [hx.2] at e
    unfold speed at e f
    linear_combination f-e
  have nj : H (S.step v j)<0 := by
    by_contra! ge
    have nn := (S.sl_iff _).mp hai.1
    linarith only [ha',ev _ hai,mul_nonneg (nn j) ge,mul_nonneg (nn h) (ge.trans hj),
      mul_nonneg (nn k) (ge.trans hk)]
  have hc : 0≤c := by
    by_contra! le
    linarith only [hf,hj,mul_le_mul_of_nonpos_right (show c≤ -1 by omega) nj.le]
  obtain ⟨x,hx,hi,h₁,h₂,h₃⟩ := T.one_cost (t:=1) (s:=c) (by decide) hc le_rfl
  have h := ev x ⟨hx,hi⟩
  rw [h₁,h₂,h₃,one_mul,zero_mul] at h
  have high := charge x ⟨hx,hi⟩ (by omega)
  have eq : j=l := by
    rcases B.all_rows hl with hl|hl|hl|hl
    · exact (ne hl.symm).elim
    · exact hl.symm
    · rw [hl] at high;omega
    rw [hl] at high;omega
  rw [←eq] at high
  exact ⟨eq,T,hw,⟨hz _ B.j0 B.ij,hz _ B.h0 B.ih,hz _ B.k0 B.ik⟩,by omega,hf⟩

end Ridge38

end Oda.Concrete.Smooth
