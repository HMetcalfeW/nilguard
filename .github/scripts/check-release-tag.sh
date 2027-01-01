#!/usr/bin/env bash
set -euo pipefail

refuse() {
  echo "::error::$1"
  exit 1
}

TAG="${TAG:-}"
GITHUB_REF="${GITHUB_REF:-}"

if [ -z "$TAG" ]; then
  refuse "TAG must be set"
fi

if [ -z "$GITHUB_REF" ]; then
  refuse "GITHUB_REF must be set"
fi

if [ "$GITHUB_REF" != "refs/heads/main" ] && [ "$GITHUB_REF" != "refs/tags/$TAG" ]; then
  refuse "This run is of $GITHUB_REF. Start it from main: gh workflow run release.yml -f tag=$TAG"
fi

newest=$(git -c versionsort.suffix=- tag --list 'v*' --sort=-v:refname | sed -n 1p) ||
  refuse "Could not list git tags"
if [ -z "$newest" ]; then
  refuse "No matching 'v*' tags were found in the repository"
fi
if [ "$TAG" != "$newest" ]; then
  refuse "Only the newest tag, '$newest', can be published, not '$TAG'. Publish that one, or tag a new version"
fi

# An empty list is not an error: it is what the first release finds.
published=$(gh release list --limit 100 --json tagName --jq '.[].tagName') ||
  refuse "Could not list the releases. Re-run the job"
if [ -n "$published" ] && grep -qxF -- "$TAG" <<<"$published"; then
  refuse "$TAG has a release already. Tag a new version, or first delete the release if it is a draft of a failed run"
fi

commit=$(git rev-parse HEAD) ||
  refuse "Could not resolve HEAD commit"
if [ -z "$commit" ]; then
  refuse "Could not resolve HEAD commit"
fi

tested=$(gh run list --workflow ci.yml --branch main --event push --status success \
  --commit "$commit" --json databaseId --jq length) ||
  refuse "Could not list the CI runs. Re-run the job"
if ! [[ $tested =~ ^[1-9][0-9]*$ ]]; then
  refuse "CI has not passed on main for $commit. If it is still running, re-run this job once it has passed. Else tag a commit of main that passed"
fi

# Strip SemVer build metadata before checking for a prerelease identifier.
tag_no_build="${TAG%%+*}"
if [[ "$tag_no_build" == *-* ]]; then
  prerelease=true
else
  prerelease=false
fi

if [ -n "${GITHUB_OUTPUT:-}" ]; then
  printf 'prerelease=%s\n' "$prerelease" >>"$GITHUB_OUTPUT"
fi
