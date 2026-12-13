import L6

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

namespace Bid
variable (A:S.Bid z i j h k t s a b m)
include A

theorem sample (Q:S.Pos i j h k 1 s e f) : m ≤ a*e+b*f := by
  obtain ⟨x,hx,hi,hj,rfl,rfl⟩:=Q
  exact A.min x ⟨hx,hi,hj⟩

theorem lower_bound (ha : 0<a) (hb:0<b) (M:S.Board v i j h k)
    (hh : ∀ x∈S.plank i j 1 s,e ≤ S.sl h x)
    (hk : ∀ x∈S.plank i j 1 s,f ≤ S.sl k x) :
    a*e+b*f<m := by
  by_contra! hm
  obtain ⟨x,hx,y,hy,hn,xe,ye⟩:=A.edge
  obtain ⟨h₁,h₂⟩:=force_low ha hb (hh x hx) (hk x hx) (xe.trans_le hm)
  obtain ⟨h₃,h₄⟩:=force_low ha hb (hh y hy) (hk y hy) (ye.trans_le hm)
  exact hn (M.eq (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)
    (h₁.symm.trans h₃) (h₂.symm.trans h₄))

end Bid

theorem Bid.axial (A:S.Bid z i j h k t s a 0 m) (ha:0<a)
    (M:S.Board v i j h k) (hx:S.Pos i j h k 0 t 0 0)
    (hch:∃n≤1,S.edgeAt i j 0 t h n) : S.Feed z i j h k t a 0 m := by
  obtain ⟨p,hp,hn,he⟩:=A.face
  simp only [Int.cast_zero,zero_mul,add_zero,Int.cast_sub,Int.cast_mul] at he
  obtain ⟨u,hu,hi,hj,hh,hk⟩:=hx
  have h₀:(S.plank i j 0 t).Nonempty:=⟨u,hu,hi,hj⟩
  obtain ⟨x,hx',hx''⟩:=M.rail_top hp h₀ (S.normal h)
  have h₁:0≤(bank S h).r p := by
    rw [bank_real];have hh: S.normal h (embed x) ≤ (S.height h:ℝ) := by
      rw [normal,extend_at];exact_mod_cast (sub_nonneg.mp ((S.sl_iff _).mp hx'.1 h))
    exact sub_nonneg.mpr (hx''.trans hh)
  have h₂:∃n,S.edgeAt i j 0 t h n ∧ a*n≤a*S.D z h-m := by
    rcases h₁.eq_or_lt with e|e
    · refine ⟨0,M.low_axis hp hn ⟨u,hu,hi,hj,by assumption,by assumption⟩ e.symm,?_⟩
      rw [← e,mul_zero] at he
      rw [mul_zero];exact_mod_cast he.le
    obtain ⟨n,hn',hc⟩:=hch
    obtain ⟨y,_,_,_,_,hy,_⟩:=A.edge
    rw [zero_mul,add_zero] at hy
    have hp':0<a*S.D z h-m := by
      exact_mod_cast (mul_pos (show 0<(a:ℝ) by exact_mod_cast ha) e).trans_eq he
    rw [← hy,← mul_sub] at hp' ⊢
    exact ⟨n,hc,mul_le_mul_of_nonneg_left
      (hn'.trans (show 1≤S.D z h-S.sl h y from Int.add_one_le_iff.mpr
        (pos_of_mul_pos_right hp' ha.le))) ha.le⟩
  obtain ⟨n,⟨x,hx,y,hy,hne,h₁,h₂⟩,hn'⟩:=h₂
  exact ⟨x,hx,y,hy,hne,by rw [h₁,h₂,zero_mul,zero_mul],by simpa [h₁] using hn'⟩

end Oda.Concrete.Smooth

