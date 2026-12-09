# Login-shell settings for the development container (installed as
# /etc/profile.d/zz-devenv.sh).

if [ -r "$HOME/.config/devenv/opencode-web-password" ]; then
  OPENCODE_PASSWORD="$(cat "$HOME/.config/devenv/opencode-web-password")"
  export OPENCODE_PASSWORD
fi

# In interactive shells, `opencode` and `opencode run` attach to the server that
# also provides the browser interface, so both show the same sessions.
opencode() {
  case "${1:-}" in
    "" | -*) command opencode --server http://127.0.0.1:4096 "$@" ;;
    run) shift; command opencode run --server http://127.0.0.1:4096 "$@" ;;
    *) command opencode "$@" ;;
  esac
}

case "$-" in
  *i*)
    PS1='\[\e[1;32m\][asi-dev]\[\e[0m\] \w \$ '
    cat <<'EOF'

  Atiyah–Singer index theorem: development environment
  ----------------------------------------------------
  lake build                   compile and check all Lean files
  lake env lean FILE.lean      check a single Lean file
  lake exe vbp build           build the Verso Blueprint website (_out/site/html-multi)
  serve-blueprint              show the Blueprint at http://localhost:8000
  serve-homepage               show the project home page at http://localhost:4000
  opencode                     start the AI coding agent
  exit                         leave this shell (the container keeps running)

  Full guide: CONTRIBUTING.md

EOF
    ;;
esac
