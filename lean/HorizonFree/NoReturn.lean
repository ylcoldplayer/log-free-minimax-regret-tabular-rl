import HorizonFree.Kernel

/-! The initial forced transition occurs only once. This is essential for
the interpretation of the extra-state construction as one mixture per episode. -/
namespace HorizonFree.Kernel
open HorizonFree.Clock HorizonFree.Size HorizonFree.States

variable {m u A : ℕ}

theorem horizon_two (hm : 1 ≤ m) : 2 ≤ Size.H m := by
  have h := width_pos (C := C m) hm
  unfold H horizon
  omega

private theorem next_root (hu : 0 < u) (ℓ : ℕ) (h : ℓ ≤ m^2) (k : Fin (scores m))
    (i : Fin (modeCount m ℓ)) : following hu ℓ h k i ≠ start := by
  rcases h.eq_or_lt with h|h
  · subst ℓ
    simp [following, terminalNode, start]
  · simp [following,h,armRoot,start]

private theorem no_active (e : Setup m u A) (ℓ : Fin (m^2)) (v : AtLayer m u ℓ.val)
    (a : Fin A) : (nextLaw sink (activeStep e a ℓ v)).p start = 0 := by
  rcases v with ⟨k,i,w|⟨y,node|⟨r,t⟩⟩⟩
  · change (nextLaw sink (armStep e ℓ k i a w)).p start = 0
    unfold armStep
    split <;> simp [nextLaw,point,push,activeNode,start]
  · dsimp only [activeStep,reportStep]
    split <;> simp [nextLaw,point,activeNode,start]
  · dsimp only [activeStep]
    split
    · simp [nextLaw,point,activeNode,start]
    · simp [nextLaw,point,next_root]

private theorem no_terminal (hu : m = 2^u) (v : Final m u) (a : Fin A) :
    (nextLaw sink (terminalStep hu a v)).p start = 0 := by
  rcases v with ⟨k,i,node|⟨r,t⟩⟩
  · dsimp only [terminalStep,reportStep]
    split <;> simp [nextLaw,point,terminalNode,start]
  · dsimp only [terminalStep]
    split <;> simp [nextLaw,point,terminalNode,start,sink]

theorem no_return (e : Setup m u A) (s : State m u) (a : Fin A) :
    (nextLaw sink (step e s a)).p start = 0 := by
  rcases s with (_|_)|v|w|⟨ℓ,x⟩
  · simp [step,resetLaw,push,point,start,resetState,nextLaw]
  · simp [step,point,start,sink,nextLaw]
  · rcases v with ⟨k,i,j,t⟩
    dsimp only [step,nextLaw,resetStep]
    split <;> simp [point,start,armRoot]
  · exact no_terminal e.hu w a
  · exact no_active e ℓ x a
end HorizonFree.Kernel
