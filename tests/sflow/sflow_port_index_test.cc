// Copyright 2024 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include "tests/sflow/sflow_util.h"

#include <string>
#include <vector>

#include "absl/time/time.h"
#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "gutil/status_matchers.h"
#include "thinkit/mock_ssh_client.h"

namespace pins {
namespace {

using ::testing::Return;

TEST(PortIndexTest, SonicUsesUnixSocket) {
  thinkit::MockSSHClient mock_ssh_client;
  EXPECT_CALL(mock_ssh_client,
              RunCommand("switch_x",
                         "sonic-db-cli -s STATE_DB keys 'PORT_INDEX_TABLE*'",
                         absl::Seconds(5)))
      .WillOnce(Return(std::string("PORT_INDEX_TABLE|Ethernet0")));

  const std::vector<std::string> port_names = {"Ethernet0"};
  EXPECT_OK(CheckStateDbPortIndexTableExists(mock_ssh_client, "switch_x",
                                            "/usr/bin/", port_names,
                                            /*is_sonic=*/true));
}

TEST(PortIndexTest, OtherSystemsKeepNativeCommand) {
  thinkit::MockSSHClient mock_ssh_client;
  EXPECT_CALL(mock_ssh_client,
              RunCommand("switch_x",
                         "/usr/tools/bin/redis-cli -n 6 keys PORT_INDEX_TABLE*",
                         absl::Seconds(5)))
      .WillOnce(Return(std::string("PORT_INDEX_TABLE|Ethernet0")));

  const std::vector<std::string> port_names = {"Ethernet0"};
  EXPECT_OK(CheckStateDbPortIndexTableExists(mock_ssh_client, "switch_x",
                                            "/usr/tools/bin/", port_names));
}

}  // namespace
}  // namespace pins
