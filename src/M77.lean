import M76

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

namespace Rise

variable (H:Rise A U r)
include H

theorem cross (Q:Tone) : Turns A U r (tip Q U (H.slope Q)):=by
  let f:=fun x y:L4=>(Q y-Q x)/(U x-U y)
  let g:=fun x:L4=>H.lo.sup' H.low (f x)
  obtain ⟨x,hx,h₁⟩:=Finset.exists_mem_eq_inf' H.high g
  obtain ⟨y,hy,h₂⟩:=Finset.exists_mem_eq_sup' H.low (f x)
  have hx' := H.hi_mem.mp hx
  have hy' := H.lo_mem.mp hy
  have take:∀a∈H.hi,∀b∈H.lo,0<U a-U b:=fun _ ha _ hb=>
    sub_pos.mpr ((H.lo_mem.mp hb).2.trans_lt (H.hi_mem.mp ha).2)
  let Z:=tip Q U (H.slope Q)
  have h₃:H.slope Q=f x y:=h₁.trans h₂
  have he:Z x=Z y:=by
    have hh:=(eq_div_iff (take x hx y hy).ne').mp h₃
    change H.slope Q*(U x-U y)=Q y-Q x at hh
    unfold Z;rw [tip_at,tip_at];linarith only [hh]
  have hb:∀b∈H.lo,Z b≤Z x:=by
    intro b h
    have hf:f x b≤H.slope Q:=(Finset.le_sup' (f x) h).trans_eq h₁.symm
    have hh:=(div_le_iff₀ (take x hx b h)).mp hf
    unfold Z;rw [tip_at,tip_at];linarith only [hh]
  have hc:∀a∈A,Z a≤Z x:=by
    intro a ha
    by_cases ht:r<U a
    · have h:=H.hi_mem.mpr ⟨ha,ht⟩
      obtain ⟨b,hb',h₄⟩:=Finset.exists_mem_eq_sup' H.low (f a)
      have hf:H.slope Q≤f a b:=(Finset.inf'_le g h).trans_eq h₄
      have hh:=(le_div_iff₀ (take a h b hb')).mp hf
      refine le_trans ?_ (hb b hb')
      unfold Z;rw [tip_at,tip_at];linarith only [hh]
    exact hb _ (H.lo_mem.mpr ⟨ha,le_of_not_gt ht⟩)
  exact ⟨⟨x,⟨hx'.1,hc⟩,hx'.2⟩,⟨y,⟨hy'.1,fun a ha=>(hc a ha).trans_eq he⟩,hy'.2⟩⟩

end Rise

end Oda.Concrete.Smooth

