module

public import RandomSandpile.Proofs.Sec9.RecurrentIdentificationClosed
public import RandomSandpile.Proofs.Sec9.RecurrentCommonZero

@[expose] public section

/-! Identification of the recurrent effective operator on recurrent backgrounds. -/

namespace RandomSandpile

/-- The recurrent and ordinary effective operators agree on recurrent backgrounds. -/
theorem recurrentOperatorIdentification : RecurrentOperatorIdentificationStmt :=
  recurrentOperatorIdentification_of_commonZero recurrent_common_zero

end RandomSandpile
