#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
node three-actual-spoke-check.js
node three-actual-spoke-long-check.js
node three-actual-spoke-closure.js P11-INV.log
