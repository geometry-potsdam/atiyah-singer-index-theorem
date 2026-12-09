import VersoManual
import VersoBlueprint.PreviewManifest
import Blueprint.Document

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc Blueprint.Document)
    args
    (extensionImpls := by exact extension_impls%)
