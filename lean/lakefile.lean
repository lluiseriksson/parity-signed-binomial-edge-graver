import Lake
open Lake DSL

package «ParityBinomialEdgeGraver» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «ParityBinomialEdgeGraver» where
  roots := #[`ParityBinomialEdgeGraver, `AuditAxioms]
